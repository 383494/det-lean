## Det-lean

用 Lean 形式化的《[行列式入门](https://github.com/septsea/det/)》, 写作过程中借助了大语言模型.  
Formalaĵo en Lean de [_Enkonduko al determinantoj_](https://github.com/septsea/det/), verkita kun helpo de grandaj lingvomodeloj.  
A Lean formalization of [_An introduction to determinants_](https://github.com/septsea/det/), written with the help of large language models.  

本仓库用 [Lean 4](https://lean-lang.org/) 与 [Mathlib](https://leanprover-community.github.io/mathlib4/) 形式化了这本书, 遵循书中的定义、命题与编号; 证明是 Lean 自己的证明, 不是对书中散文的转录.  
Ĉi tiu deponejo formaligas la libron en [Lean 4](https://lean-lang.org/) sur [Mathlib](https://leanprover-community.github.io/mathlib4/), sekvante ĝiajn difinojn, asertojn kaj numeradon; la pruvoj estas propraj al Lean, ne transskribo de la prozo de la libro.  
This repository formalizes the book in [Lean 4](https://lean-lang.org/) on top of [Mathlib](https://leanprover-community.github.io/mathlib4/), following its definitions, statements and numbering; the proofs are Lean's own, not a transcription of the book's prose.  

`DetLean/Chapter/` 对应书的十章, `DetLean/Appendix/` 对应附录, `DetLean/Afterstories/` 对应后记 (伴随矩阵、秩、Pfaffian、结式等), `DetLean/Matrix/`、`DetLean/Determinant/` 与 `DetLean/Permutation.lean` 存放共用的矩阵、行列式与排列设置, `notes/inventory/` 逐章列出书中带编号的环境.  
`DetLean/Chapter/` sekvas la dek ĉapitrojn, `DetLean/Appendix/` la aldonaĵojn, `DetLean/Afterstories/` la postrakontojn (adjunktaj matricoj, rango, Pfafianoj, rezultantoj kaj pli), `DetLean/Matrix/`, `DetLean/Determinant/` kaj `DetLean/Permutation.lean` enhavas la komunan agordon pri matricoj, determinantoj kaj permutoj, kaj `notes/inventory/` listigas la numeritajn mediojn de la libro ĉapitro post ĉapitro.  
`DetLean/Chapter/` follows the ten chapters, `DetLean/Appendix/` the appendices, `DetLean/Afterstories/` the afterstories (adjugate matrices, rank, Pfaffians, resultants and more), `DetLean/Matrix/`, `DetLean/Determinant/` and `DetLean/Permutation.lean` hold the shared matrix, determinant and permutation setup, and `notes/inventory/` lists the numbered environments of the book chapter by chapter.  

大部分命题已完全证明; 仍有少量证明是 `sorry`, 它们都在 `DetLean/Afterstories/` 中 (`062_Pfaffians.lean`, `063_Resultants.lean`, `064_Miscellaneous.lean`), 每处都有注释说明书中的证明做了什么.  
Plej multaj asertoj estas plene pruvitaj; kelkaj pruvoj ankoraŭ estas `sorry`, ĉiuj en `DetLean/Afterstories/` (`062_Pfaffians.lean`, `063_Resultants.lean`, `064_Miscellaneous.lean`), ĉiu komentita per tio, kion faras la pruvo de la libro.  
Most statements are fully proved; a few proofs are still `sorry`, all in `DetLean/Afterstories/` (`062_Pfaffians.lean`, `063_Resultants.lean`, `064_Miscellaneous.lean`), each commented with what the book's proof does.  

协议: [WTFPL+](./LICENSE).  
Permesilo: [WTFPL+](./LICENSE).  
License: [WTFPL+](./LICENSE).  
