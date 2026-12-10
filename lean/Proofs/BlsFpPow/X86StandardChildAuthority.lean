import Proofs.BlsFpPow.X86StandardChildGeometry

namespace Crypto.BlsFpPow.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority)

namespace StandardCall

def childAuthority (base : Val) (s : Cpu) (a : Authority) : Authority where
  readable p := a.readable p ∧ (Crypto.BlsFpMul.X86_64.StandardCall.callScope base s).protected p
  writable p := a.writable p ∧ (Crypto.BlsFpMul.X86_64.StandardCall.callScope base s).exclusive p
  executable p := a.executable p ∧ (Crypto.BlsFpMul.X86_64.StandardCall.callScope base s).protected p

theorem child_authority_scoped (base : Val) (s : Cpu) (a : Authority) :
    ScopedAuthority (Crypto.BlsFpMul.X86_64.StandardCall.callScope base s) (childAuthority base s a) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

theorem child_authority_code {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.StandardCall.codeRegion base).Contains p) (allowed : a.executable p) :
    (childAuthority base s a).executable p := ⟨allowed, .inl (.inl within)⟩

theorem child_authority_left {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.StandardCall.leftRegion s).Contains p) (allowed : a.readable p) :
    (childAuthority base s a).readable p := by
  refine ⟨allowed, ?_⟩
  by_cases output : (Crypto.BlsFpMul.X86_64.StandardCall.resultRegion s).Contains p
  · exact .inr (.inl output)
  · exact .inl (.inr (.inr (.inr ⟨.inl within, output⟩)))

theorem child_authority_right {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.StandardCall.rightRegion s).Contains p) (allowed : a.readable p) :
    (childAuthority base s a).readable p := by
  refine ⟨allowed, ?_⟩
  by_cases output : (Crypto.BlsFpMul.X86_64.StandardCall.resultRegion s).Contains p
  · exact .inr (.inl output)
  · exact .inl (.inr (.inr (.inr ⟨.inr within, output⟩)))

theorem child_authority_pool {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.StandardCall.poolRegion base).Contains p) (allowed : a.readable p) :
    (childAuthority base s a).readable p := ⟨allowed, .inl (.inr (.inl within))⟩

theorem child_authority_link {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.StandardCall.linkRegion s).Contains p) (allowed : a.readable p) :
    (childAuthority base s a).readable p := ⟨allowed, .inl (.inr (.inr (.inl within)))⟩

theorem child_authority_scratch_read {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion s).Contains p) (allowed : a.readable p) :
    (childAuthority base s a).readable p := ⟨allowed, .inr (.inr within)⟩

theorem child_authority_scratch_write {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion s).Contains p) (allowed : a.writable p) :
    (childAuthority base s a).writable p := ⟨allowed, .inr within⟩

theorem child_authority_output {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.StandardCall.resultRegion s).Contains p) (allowed : a.writable p) :
    (childAuthority base s a).writable p := ⟨allowed, .inl within⟩

theorem product_grants {base : Val} {entry : Cpu} {a : Authority} {s : Cpu} {op : Instr}
    {data : List Crypto.ARM64.Imported.DataAccess} (g : PermittedAccesses (childAuthority base entry a) s op data) :
    PermittedAccesses a s op data := by
  refine ⟨fun p h => ⟨(g.1 p h).1, (g.1 p h).2.1⟩, ?_⟩
  intro item present p inside
  have permission := g.2 item present p inside
  refine ⟨permission.1, ?_⟩
  cases writes : item.write <;> simp only [writes, ite_true, ite_false, childAuthority] at permission ⊢ <;> exact permission.2.1

theorem product_weaken {base : Val} {entry s t : Cpu} {ops : List Instr} {events : List Crypto.X86_64.Event} {a : Authority}
    (run : Crypto.BlsFpMul.X86_64.StandardCall.Replay base (childAuthority base entry a) s ops events t) :
    Crypto.BlsFpMul.X86_64.StandardCall.Replay base a s ops events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed granted _ ih => exact .step live fetched form observed (product_grants granted) ih

end StandardCall

namespace ADX

def childAuthority (base : Val) (s : Cpu) (a : Authority) : Authority where
  readable p := a.readable p ∧ (Crypto.BlsFpMul.X86_64.ADX.callScope base s).protected p
  writable p := a.writable p ∧ (Crypto.BlsFpMul.X86_64.ADX.callScope base s).exclusive p
  executable p := a.executable p ∧ (Crypto.BlsFpMul.X86_64.ADX.callScope base s).protected p

theorem child_authority_scoped (base : Val) (s : Cpu) (a : Authority) :
    ScopedAuthority (Crypto.BlsFpMul.X86_64.ADX.callScope base s) (childAuthority base s a) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

theorem child_authority_code {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.ADX.codeRegion base).Contains p) (allowed : a.executable p) :
    (childAuthority base s a).executable p := ⟨allowed, .inl (.inl within)⟩

theorem child_authority_left {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.ADX.leftRegion s).Contains p) (allowed : a.readable p) :
    (childAuthority base s a).readable p := by
  refine ⟨allowed, ?_⟩
  by_cases output : (Crypto.BlsFpMul.X86_64.ADX.resultRegion s).Contains p
  · exact .inr (.inl output)
  · exact .inl (.inr (.inr (.inr ⟨.inl within, output⟩)))

theorem child_authority_right {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.ADX.rightRegion s).Contains p) (allowed : a.readable p) :
    (childAuthority base s a).readable p := by
  refine ⟨allowed, ?_⟩
  by_cases output : (Crypto.BlsFpMul.X86_64.ADX.resultRegion s).Contains p
  · exact .inr (.inl output)
  · exact .inl (.inr (.inr (.inr ⟨.inr within, output⟩)))

theorem child_authority_pool {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.ADX.poolRegion base).Contains p) (allowed : a.readable p) :
    (childAuthority base s a).readable p := ⟨allowed, .inl (.inr (.inl within))⟩

theorem child_authority_link {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.ADX.linkRegion s).Contains p) (allowed : a.readable p) :
    (childAuthority base s a).readable p := ⟨allowed, .inl (.inr (.inr (.inl within)))⟩

theorem child_authority_scratch_read {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.ADX.scratchRegion s).Contains p) (allowed : a.readable p) :
    (childAuthority base s a).readable p := ⟨allowed, .inr (.inr within)⟩

theorem child_authority_scratch_write {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.ADX.scratchRegion s).Contains p) (allowed : a.writable p) :
    (childAuthority base s a).writable p := ⟨allowed, .inr within⟩

theorem child_authority_output {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (within : (Crypto.BlsFpMul.X86_64.ADX.resultRegion s).Contains p) (allowed : a.writable p) :
    (childAuthority base s a).writable p := ⟨allowed, .inl within⟩

theorem product_grants {base : Val} {entry : Cpu} {a : Authority} {s : Cpu} {op : Instr}
    {data : List Crypto.ARM64.Imported.DataAccess} (g : PermittedAccesses (childAuthority base entry a) s op data) :
    PermittedAccesses a s op data := by
  refine ⟨fun p h => ⟨(g.1 p h).1, (g.1 p h).2.1⟩, ?_⟩
  intro item present p inside
  have permission := g.2 item present p inside
  refine ⟨permission.1, ?_⟩
  cases writes : item.write <;> simp only [writes, ite_true, ite_false, childAuthority] at permission ⊢ <;> exact permission.2.1

theorem product_weaken {base : Val} {entry s t : Cpu} {ops : List Instr} {events : List Crypto.X86_64.Event} {a : Authority}
    (run : Crypto.BlsFpMul.X86_64.ADX.Replay base (childAuthority base entry a) s ops events t) :
    Crypto.BlsFpMul.X86_64.ADX.Replay base a s ops events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed granted _ ih => exact .step live fetched form observed (product_grants granted) ih

end ADX

end Crypto.BlsFpPow.X86_64.Standard
