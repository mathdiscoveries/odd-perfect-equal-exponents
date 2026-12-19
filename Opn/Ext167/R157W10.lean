/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R157Data

@[expose] public section

namespace Ext167.R157

open T2

theorem w2_chunk_10 : allRange (fastW2At cert) 205 19 = true := by decide +kernel

end Ext167.R157
