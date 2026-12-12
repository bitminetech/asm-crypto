import Proofs.KzgFrPow.X86Scan
import Proofs.X25519Mul.X86Public
import Proofs.KzgFrMul.X86Access

namespace Crypto.Kzg.FrPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe)
open Crypto.X25519.Invert.X86_64 (shiftByCL testLowBit shift_data test_data decrement decrement_effect)
open Crypto.Poly1305.X86_64 (move move_effect localAccesses)

theorem powEvents_append (pre tail : List Instr) (s : Cpu) :
    powEvents (pre ++ tail) s = powEvents pre s ++ powEvents tail (execute pre s) := by
  induction pre generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, powEvents, ih, execute, List.foldl_cons]

theorem scalar_events {ops : List Instr} (regular : ops.all (fun i => !checkedSIMD i) = true) (s : Cpu) :
    powEvents ops s = publicEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at regular
    simp only [powEvents, powAccessed, regular.1, Bool.false_eq_true, if_false, publicEvents, ih regular.2]

private theorem prefix_observe {s t : Cpu} (i : Fin 256) (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (ptr : s.regs.get .rbp = t.regs.get .rbp)
    (nS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (nT : t.regs.get .r12 = BitVec.ofNat 64 i.val) :
    publicEvents exponentPrefix s = publicEvents exponentPrefix t := by
  let a (u : Cpu) := step (move .rcx .r12) u
  let b (u : Cpu) := step selectLimb (a u)
  let c (u : Cpu) := step tableLoad (b u)
  have liveA (u : Cpu) (h : u.ms = none) : (a u).ms = none :=
    (congrArg Cpu.ms (move_effect u .rcx .r12 h)).trans h
  have pcA (u : Cpu) (h : u.ms = none) : (a u).rip = u.rip + 3#64 :=
    congrArg Cpu.rip (move_effect u .rcx .r12 h)
  have pcB (u : Cpu) (h : u.ms = none) : (b u).rip = (a u).rip + 4#64 :=
    (select_limb_effect (a u) (liveA u h)).2.1
  have pcC (u : Cpu) (h : u.ms = none) : (c u).rip = (b u).rip + 5#64 :=
    congrArg Cpu.rip (load_effect (b u) (select_limb_effect (a u) (liveA u h)).2.2.2.2.2)
  have address (u : Cpu) (h : u.ms = none) (n : u.regs.get .r12 = BitVec.ofNat 64 i.val) :
      localAccesses (b u) tableLoad = some [⟨false, tableAddress u i.val, 8⟩] := by
    change some [(⟨false, tableOperand.addr (b u) ((b u).rip + 5#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
    rw [show tableOperand.addr (b u) ((b u).rip + 5#64) = _ from table_grant_addr i h n]
  have data : localAccesses (b s) tableLoad = localAccesses (b t) tableLoad := by
    rw [address s liveS nS, address t liveT nT, tableAddress, tableAddress, ptr]
  have x := (pcA s liveS).trans ((congrArg (· + 3#64) pc).trans (pcA t liveT).symm)
  have y := (pcB s liveS).trans ((congrArg (· + 4#64) x).trans (pcB t liveT).symm)
  have z := (pcC s liveS).trans ((congrArg (· + 5#64) y).trans (pcC t liveT).symm)
  change (s.rip, _, _) :: ((a s).rip, _, _) :: ((b s).rip, _, _) :: ((c s).rip, _, _) :: [] =
    (t.rip, _, _) :: ((a t).rip, _, _) :: ((b t).rip, _, _) :: ((c t).rip, _, _) :: []
  rw [pc, x, y, z, data]
  rfl

private theorem TestKind.public_scalar {s t : Cpu} (kind : TestKind) (i : Fin 256) (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (ptr : s.regs.get .rbp = t.regs.get .rbp)
    (nS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (nT : t.regs.get .r12 = BitVec.ofNat 64 i.val) :
    publicEvents kind.code s = publicEvents kind.code t := by
  let a := execute exponentPrefix s
  let b := execute exponentPrefix t
  have e := exponent_prefix s i liveS nS
  have f := exponent_prefix t i liveT nT
  have ap : a.rip = b.rip := e.1.trans ((congrArg (· + 15#64) pc).trans f.1.symm)
  have al : a.ms = none := e.2.2.2.1
  have bl : b.ms = none := f.2.2.2.1
  obtain ⟨_, sa, la, _⟩ := shift_data a al
  obtain ⟨_, sb, lb, _⟩ := shift_data b bl
  obtain ⟨_, ta, _, _⟩ := test_data (step shiftByCL a) la
  obtain ⟨_, tb, _, _⟩ := test_data (step shiftByCL b) lb
  have sp : (step shiftByCL a).rip = (step shiftByCL b).rip := sa.trans ((congrArg (· + 3#64) ap).trans sb.symm)
  have tp : (step testLowBit (step shiftByCL a)).rip = (step testLowBit (step shiftByCL b)).rip :=
    ta.trans ((congrArg (· + 2#64) sp).trans tb.symm)
  rw [TestKind.code, publicEvents_append, publicEvents_append, prefix_observe i liveS liveT pc ptr nS nT]
  congr 1
  change (a.rip, _, _) :: ((step shiftByCL a).rip, _, _) :: ((step testLowBit (step shiftByCL a)).rip, _, _) :: [] =
    (b.rip, _, _) :: ((step shiftByCL b).rip, _, _) :: ((step testLowBit (step shiftByCL b)).rip, _, _) :: []
  rw [ap, sp, tp]
  rfl

private theorem TestKind.latch_public_scalar {s t : Cpu} (kind : TestKind) (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) : publicEvents kind.latch s = publicEvents kind.latch t := by
  have a : (step decrement s).rip = s.rip + 4#64 := congrArg Cpu.rip (decrement_effect s liveS)
  have b : (step decrement t).rip = t.rip + 4#64 := congrArg Cpu.rip (decrement_effect t liveT)
  change (s.rip, _, _) :: ((step decrement s).rip, _, _) :: [] =
    (t.rip, _, _) :: ((step decrement t).rip, _, _) :: []
  rw [a, b, pc]
  rfl

theorem TestKind.public {s t : Cpu} (kind : TestKind) (i : Fin 256) (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (ptr : s.regs.get .rbp = t.regs.get .rbp)
    (nS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (nT : t.regs.get .r12 = BitVec.ofNat 64 i.val) :
    powEvents kind.code s = powEvents kind.code t := by
  have scalar : kind.code.all (fun i => !checkedSIMD i) = true := by cases kind <;> decide +kernel
  rw [scalar_events scalar, scalar_events scalar]
  exact kind.public_scalar i liveS liveT pc ptr nS nT

theorem TestKind.latch_public {s t : Cpu} (kind : TestKind) (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) : powEvents kind.latch s = powEvents kind.latch t := by
  have scalar : kind.latch.all (fun i => !checkedSIMD i) = true := by cases kind <;> decide +kernel
  rw [scalar_events scalar, scalar_events scalar]
  exact kind.latch_public_scalar liveS liveT pc

end Crypto.Kzg.FrPow.X86_64
