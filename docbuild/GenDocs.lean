import DocGen4

open Lean System IO DocGen4 DocGen4.Output DocGen4.Process

/-- Build a GitHub source linker for `GameTheoryLib` modules at the given commit or branch. -/
private def gameTheoryLibSourceLinker (repoBlobBase : String) (module : Name) :
    Option DeclarationRange → String :=
  let parts := module.components.map (Name.toString (escape := false))
  let path := "/".intercalate parts
  SourceLinker.mkGithubSourceLinker s!"{repoBlobBase}/{path}.lean"

/--
Generate `doc-gen4` HTML documentation strictly for `GameTheoryLib.*` modules
(theory, examples and paper maps), keeping `env.const2ModIdx` so all
imported Mathlib/Init/Std/Lean identifiers remain hyperlinked while keeping the
generated site, sidebar, and search index compact and fast.
-/
def main (args : List String) : IO UInt32 := do
  let buildDir : FilePath :=
    match args with
    | dir :: _ => dir
    | [] => ".lake/build"
  let repoBlobBase : String :=
    match args with
    | _ :: url :: _ => url
    | _ => "https://github.com/GameTheoryLib/GameTheoryLib/blob/main"

  initSearchPath (← findSysroot)
  let env ← DocGen4.envOfImports #[`GameTheoryLib, `GameTheoryLib.Examples, `GameTheoryLib.Papers]
  let metaConfig := {
    maxHeartbeats := 100000000
    options :=
      Options.empty
        |>.setBool `pp.tagAppFns true
        |>.setBool `pp.funBinderTypes true
        |>.setBool `debug.skipKernelTC true
        |>.setBool `Elab.async false
    fileName := default
    fileMap := default
  }
  let res ← Prod.fst <$> Meta.MetaM.toIO
    (DocGen4.Process.process (.analyzePrefixModules `GameTheoryLib))
    metaConfig { env := env } {} {}

  let targetModules := res.moduleInfo.keys.toArray.qsort Name.lt
  let hierarchy := Hierarchy.fromArray targetModules
  let baseConfig : SiteBaseContext := {
    buildDir := buildDir
    depthToRoot := 0
    currentName := none
    hierarchy := hierarchy
    refs := #[]
  }

  let siteCtx : SiteContext := {
    result := res
    sourceLinker := gameTheoryLibSourceLinker repoBlobBase
    refsMap := {}
  }

  -- Prepare static doc-gen4 assets, index, search, navbar, and find pages.
  htmlOutputSetup baseConfig #[]

  -- Render each GameTheoryLib module page and collect search/instance/import index data.
  let mut index : JsonIndex := {}
  for modName in targetModules do
    let some mod := res.moduleInfo[modName]? | continue
    let moduleConfig := { baseConfig with
      depthToRoot := modName.components.dropLast.length
      currentName := some modName
    }
    let (moduleHtml, state) := moduleToHtml mod |>.run {} siteCtx moduleConfig
    if !state.errors.isEmpty then
      throw <| IO.userError s!"Errors generating HTML for '{modName}': {state.errors}"
    let outFile := basePath buildDir / moduleNameToFile modName
    if let some parent := outFile.parent then
      FS.createDirAll parent
    writeFileAtomic outFile moduleHtml.render

    let (jsonMod, _) := moduleToJsonModule mod |>.run {} siteCtx baseConfig
    index := index.addModule jsonMod |>.run baseConfig

  let declarationDir := basePath buildDir / "declarations"
  FS.createDirAll declarationDir
  writeFileAtomic (declarationDir / "declaration-data.bmp") (toJson index).compress
  IO.println s!"Generated doc-gen4 HTML for {targetModules.size} GameTheoryLib modules in {basePath buildDir}"
  return 0
