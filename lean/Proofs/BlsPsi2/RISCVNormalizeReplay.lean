import Proofs.BlsPsi2.RISCVNormalizeTrace
import Proofs.BlsPsi2.RISCVThroughNeg

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.BlsFp12Conjugate (copiedRegion)

def normalSchedule (pc dst src : Addr) : Nat → List (List Access)
  | 0 => []
  | n+1 => normalSchedule pc dst src n ++
      normalEvents pc (dst+BitVec.ofNat 64 (8*n)) (src+BitVec.ofNat 64 (8*n))

def zeroSchedule (pc dst : Addr) : Nat → List (List Access)
  | 0 => []
  | n+1 => zeroSchedule pc dst n ++ zeroEvents pc (dst+BitVec.ofNat 64 (8*n))

private theorem normal_window {base : Addr} {c : Invocation base} {s t : CPU} {n : Nat}
    (known : Normalized s t n) (ctx : Context c t) (fits : n < 6)
    (reads : ∀ i < 6, (Access.read (s.reg 14+BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true)
    (writes : ∀ i < 6, (Access.write (s.reg 13+BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true) :
    SizedWindows 8 [14] [13] t := by
  constructor
  · intro r h off _ limit
    have reg : r = 14 := List.mem_singleton.mp h
    have zero : off = 0 := by omega
    subst r
    subst off
    rw [known.src,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact ctx.permission _ (reads n fits)
  · intro r h off _ limit
    have reg : r = 13 := List.mem_singleton.mp h
    have zero : off = 0 := by omega
    subst r
    subst off
    rw [known.dst,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact ctx.permission _ (writes n fits)

attribute [local irreducible] normalMany in
theorem normal_many_path {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (pc : s.pc = base+178#64)
    (dst : (copiedRegion (s.reg 13) 6).Valid) (src : (copiedRegion (s.reg 14) 6).Valid)
    (apart : (copiedRegion (s.reg 13) 6).Disjoint (copiedRegion (s.reg 14) 6))
    (count : s.reg 12 = 6#64)
    (reads : ∀ i < 6, (Access.read (s.reg 14+BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true)
    (writes : ∀ i < 6, (Access.write (s.reg 13+BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true)
    (n : Nat) (fits : n ≤ 6) :
    Replay riscvInstructions base s (normalSchedule s.pc (s.reg 13) (s.reg 14) n) (normalMany s n) := by
  induction n with
  | zero => rw [normalMany]; exact .nil _
  | succ n ih =>
    let middle := normalMany s n
    have previous := ih (by omega)
    have before := ctx.advance previous
    have facts : Normalized s middle n := normalized_many s dst src apart count n (by omega)
    have same : middle.pc = s.pc := facts.pc.trans (if_neg (by omega))
    have last := normal_replay (same.trans pc) (before.mapped.loaded .wrapper) (before.mapped.grants .wrapper)
      (normal_window facts before (by omega) reads writes)
    rw [same,facts.dst,facts.src] at last
    rw [normalMany]
    exact append_replay previous last

private theorem zero_window {base : Addr} {c : Invocation base} {s t : CPU} {n : Nat}
    (known : Cleared s t n) (ctx : Context c t) (fits : n < 6)
    (writes : ∀ i < 6, (Access.write (s.reg 13+BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true) :
    SizedWindows 8 [] [13] t := by
  refine ⟨by simp,?_⟩
  intro r h off _ limit
  have reg : r = 13 := List.mem_singleton.mp h
  have zero : off = 0 := by omega
  subst r
  subst off
  rw [known.dst,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  exact ctx.permission _ (writes n fits)

attribute [local irreducible] clearMany in
theorem zero_many_path {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (pc : s.pc = base+196#64) (zero : s.reg 10 = 0#64) (count : s.reg 12 = 6#64)
    (writes : ∀ i < 6, (Access.write (s.reg 13+BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true)
    (n : Nat) (fits : n ≤ 6) :
    Replay riscvInstructions base s (zeroSchedule s.pc (s.reg 13) n) (clearMany s n) := by
  induction n with
  | zero => rw [clearMany]; exact .nil _
  | succ n ih =>
    let middle := clearMany s n
    have previous := ih (by omega)
    have before := ctx.advance previous
    have facts : Cleared s middle n := cleared_many s zero count n (by omega)
    have same : middle.pc = s.pc := facts.pc.trans (if_neg (by omega))
    have last := zero_replay (same.trans pc) (before.mapped.loaded .wrapper) (before.mapped.grants .wrapper)
      (zero_window facts before (by omega) writes)
    rw [same,facts.dst] at last
    rw [clearMany]
    exact append_replay previous last

end Crypto.BlsPsi2.RISCV64
