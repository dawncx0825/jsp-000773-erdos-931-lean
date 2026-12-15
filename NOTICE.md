# Sources and attribution

The [problem statement](JSP773/Statement.lean) and the displayed statement
of `JSP773.erdos_931` in [Solution](JSP773/Solution.lean) reproduce the
main theorem type from [Formal Conjectures, lines 39–42](https://github.com/google-deepmind/formal-conjectures/blob/1888ddd409b7063999cf825847611f92f786f481/FormalConjectures/ErdosProblems/931.lean#L39-L42).
Copyright 2025 The Formal Conjectures Authors. The excerpt is licensed under
the [Apache License, Version 2.0](licenses/Apache-2.0.txt). The namespace,
declaration names, local definitions and proof are changed here. The
variants in that file are outside the scope of this project.

Peilin Liu supplied the strategy and finite data in
[the main note](https://github.com/peilinliu66-dev/number-theory-notes/blob/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/JSP-000773.md)
and [Appendices A–D](https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931).
They are mathematical inputs to the present development. The attached
computations use the selected coefficient tables and witnesses. The
kernel checks the properties required from those values.

Xiru An ([@dawncx0825](https://github.com/dawncx0825)) is the author
and submitter of the accompanying manuscript and directed this
formalization. Claude and OpenAI Codex provided substantial assistance
with derivations, writing and debugging Lean proofs, certificate
generators, testing and exposition. The formalization uses a reduction
through the pinned [OpenAI Lean library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
and Mathlib. Those dependencies retain their own authorship and licenses.
The proposed credit describes this project and its submission. It does
not imply sole manual authorship or priority over earlier work.
