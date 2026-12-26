# CMOP11 C4 implementation plan

I checked the journal numbering against pp. 474–503 and the images of
Figures 1–2 against arXiv v2 pp. 1–2 and 6–7. The journal has 15 theorems,
12 lemmas (including A.1), three propositions, three corollaries and four
examples. The preprint numbers the graph in journal Example 2.1 as 2.2.

1. In `GameTheoryLib/Examples/NormalForm/CMOP11.lean`, index the roads
   by bits in order $(s,d_1,d_2)$. Take minus the number of drivers
   sharing with $s$ as potential. Show the residual has zero divergence
   and use the Hodge projections to verify the two flows on the entire
   cube. Use the same game to test the distinction between local
   consistency and harmonicity in §3. Check all four edges of the journal
   Battle of the Sexes matrix and its two pure equilibria.
2. In `GameTheoryLib/Papers/Candogan2011.lean`, delegate each journal
   result to the corresponding leaf APIs. Preserve the published parts,
   including the five pseudoinverse identities and nine dimensions.
   Use positive action counts where required, two active players for
   Proposition 5.1 and Haar genericity in Appendix B. Separate footnote 7
   and the preprint's §5.3 from the 37 journal entries. Record source
   qualifications in [the proof notes](CMOP11-errata.md).
3. Keep `GameTheoryLib/Papers.lean` outside the root import. Exercise
   both opt-in imports in their own consumers, check the import boundary
   and include the paper in the audit, catalog and doc-gen4 environment.
4. Build `papers.html` from checked declaration summaries, an ordered
   edition inventory and citation metadata. Retain direct proof links
   while separating paper counts from theory and examples. Test coverage,
   links, and graph membership. Update the blueprint and contributor
   docs, then run `node check.mjs --refresh` and `git diff --check`.
