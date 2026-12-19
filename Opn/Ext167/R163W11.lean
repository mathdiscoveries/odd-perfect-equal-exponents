/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R163Data

@[expose] public section

namespace Ext167.R163

open T2

set_option maxRecDepth 16384 in
theorem w2_chunk_11 : allRange (fastW2At cert) 209 18 = true := by decide +kernel

end Ext167.R163
