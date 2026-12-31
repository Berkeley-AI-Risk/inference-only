# Provenance and license notices

The proof books and replay infrastructure are covered by the repository's
[project license](../../../LICENSE-SCOPE.md). The generated numerical
tables use the [pinned stories260K checkpoint](https://huggingface.co/karpathy/tinyllamas/tree/0bd21da7698eaf29a0d7de3992de8a46ef624add/stories260K)
from Andrej Karpathy's TinyLlamas model repository, which declares the MIT
license. [TinyLlamas MIT permission and warranty notice](TinyLlamas-MIT.txt).

The included fit14 netlist is the device-specific output of GowinSynthesis for the project design. Its primitive instances reference the separately supplied Gowin simulation library. The netlist embeds model-derived ROM initialization values. The project license applies to the project-owned portions, and upstream terms continue to apply to third-party components. The optional three PLL input files come from the pinned Sipeed board example or the original fit14 project and retain their upstream notices. The hardware manifest records their identities.

The [VL patch](acl2-8.7-vl-nonblocking.patch) modifies
`centaur/sv/vl/svstmt-compile.lisp` from the ACL2 Community Books.
The contact details below come from the original notice. Its web
address now leads to unrelated content. For the source, see the ACL2
Community Books file named above.

```text
SV - Symbolic Vector Hardware Analysis Framework
Copyright (C) 2014-2015 Centaur Technology

Contact:
  Centaur Technology Formal Verification Group
  7600-C N. Capital of Texas Highway, Suite 300, Austin, TX 78731, USA.
  http://www.centtech.com/

License: (An MIT/X11-style license)

  Permission is hereby granted, free of charge, to any person obtaining a
  copy of this software and associated documentation files (the "Software"),
  to deal in the Software without restriction, including without limitation
  the rights to use, copy, modify, merge, publish, distribute, sublicense,
  and/or sell copies of the Software, and to permit persons to whom the
  Software is furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in
  all copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
  FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
  DEALINGS IN THE SOFTWARE.

Original author: Sol Swords <sswords@centtech.com>
```
