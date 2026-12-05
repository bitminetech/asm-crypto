import Proofs.BlsFp12MulLine.RISCVSerial
import Proofs.BlsFp6Add.RISCVTrace
import Proofs.BlsFp6Sub.RISCVTrace
import Proofs.BlsFp6MulV.RISCVTrace
import Proofs.BlsFp2Add.RISCVPath
import Proofs.BlsFp2Sub.RISCVPath
import Proofs.BlsFp2MulNr.RISCVTrace
import Proofs.BlsFp2Mul.RISCVTrace

namespace Crypto.BlsFp12MulLine.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked publicPath)
open Crypto.BlsFp12Conjugate.RISCV64 (source target runCopy copyLoop copy_prefix_effect)

set_option maxRecDepth 18000

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  result : s.reg 10#5 = t.reg 10#5
  left : s.reg 11#5 = t.reg 11#5
  link : s.reg 1#5 = t.reg 1#5

theorem SamePublic.layout {s t : CPU} (h : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsFp12MulLine.RISCV64.layout
  rw [show s.reg 2 = t.reg 2 from h.stack, show s.reg 10 = t.reg 10 from h.result,
    show s.reg 11 = t.reg 11 from h.left]

private theorem none_public (s t : CPU) : ∀ r ∈ ([] : List Reg) ++ [], s.reg r = t.reg r := by simp

private theorem stack_public {s t : CPU} (sp : s.reg 2#5 = t.reg 2#5) :
    ∀ r ∈ ([2#5] : List Reg), s.reg r = t.reg r := by
  intro r h
  obtain rfl := List.mem_singleton.mp h
  exact sp

private theorem capture_public {s t : CPU} (same : SamePublic s t) :
    observations capture s = observations capture t := by
  have alloc := sized_phase_public entry_checks.2.2.1 (by decide +kernel) same.pc (none_public _ _)
  have pc : (runDecoded allocate s).pc = (runDecoded allocate t).pc := by
    rw [(allocated_registers s).1, (allocated_registers t).1, same.pc]
  have sp : (runDecoded allocate s).reg 2#5 = (runDecoded allocate t).reg 2#5 := by
    have spS : (runDecoded allocate s).reg 2#5 = (layout s).scratch := (allocated_registers s).2
    have spT : (runDecoded allocate t).reg 2#5 = (layout t).scratch := (allocated_registers t).2
    rw [spS, spT, same.layout]
  have stores := sized_phase_public entry_checks.2.2.2 (by decide +kernel) pc (by
    intro r member
    exact stack_public sp r (by change r ∈ [] ++ [2#5] at member; exact member))
  rw [show capture = allocate ++ spill by decide +kernel, observations_append, observations_append, alloc, stores]

private theorem dispatch_public (site : Site) (off : Nat) {s t : CPU} (pc : s.pc = t.pc) :
    observations (arguments site ++ [call site off]) s = observations (arguments site ++ [call site off]) t := by
  have checked (d r : Reg) (o : Nat) : sizedPhaseChecked 8 [] [] [address d r o] = true := by
    unfold address
    split
    · rfl
    · split <;> rfl
  have straight (d r : Reg) (o : Nat) : (address d r o).linear = true := by
    unfold address
    split
    · rfl
    · split <;> rfl
  have cons (i : Op) (l : List Op) (head : sizedPhaseChecked 8 [] [] [i] = true)
      (tail : sizedPhaseChecked 8 [] [] l = true) : sizedPhaseChecked 8 [] [] (i :: l) = true := by
    simp only [sizedPhaseChecked, List.all_cons, List.all_nil, Bool.and_true] at head
    simp only [sizedPhaseChecked, List.all_cons, head, Bool.true_and]
    exact tail
  have callChecked : sizedPhaseChecked 8 [] [] [call site off] = true := rfl
  have whole : sizedPhaseChecked 8 [] [] (arguments site ++ [call site off]) = true ∧
      publicPath (arguments site ++ [call site off]) = true := by
    cases site <;> rename_i d op
    all_goals cases op <;> simp only [out_instruction, Site.firstArg, Site.secondArg, Option.toList, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, publicPath, straight, Bool.and_true]
    all_goals
      refine ⟨?_, trivial⟩
      first | exact cons _ _ (checked _ _ _) (cons _ _ (checked _ _ _) (cons _ _ (checked _ _ _) callChecked))
            | exact cons _ _ (checked _ _ _) (cons _ _ (checked _ _ _) callChecked)
  exact sized_phase_public whole.1 whole.2 pc (none_public _ _)

private theorem child_public {s t childA childB beforeA beforeB : CPU} {site : Site} {off : Nat}
    {headA headB e f : List (List Access)} (same : SamePublic s t)
    (a : Dispatch s beforeA childA site off headA) (b : Dispatch t beforeB childB site off headB)
    (x : ChildTrace s childA site e) (y : ChildTrace t childB site f) : e = f := by
  have pc : childA.pc = childB.pc := by
    rw [a.placed.pc, b.placed.pc]
    simp only [anchor, same.pc]
  have sp : childA.reg 2#5 = childB.reg 2#5 := by rw [a.placed.stack, b.placed.stack, same.layout]
  have dst : childA.reg 10#5 = childB.reg 10#5 := by rw [a.placed.output, b.placed.output, same.layout]
  have left : childA.reg 11#5 = childB.reg 11#5 := by rw [a.placed.first, b.placed.first, same.layout]
  have right (op : Operand) (h : site.secondArg = some op) :
      childA.reg 12#5 = childB.reg 12#5 := by rw [a.placed.second op h, b.placed.second op h, same.layout]
  have link : childA.reg 1#5 = childB.reg 1#5 := by rw [a.ret, b.ret, same.pc]
  cases x with
  | multiply u hu =>
    cases y with
    | multiply v hv =>
      have shared : u.cpu.pc = v.cpu.pc := congrArg CPU.pc hu |>.trans (pc.trans (congrArg CPU.pc hv).symm)
      have exactBase := u.pc.symm.trans (shared.trans v.pc)
      cases exactBase
      exact BlsFp2Mul.RISCV64.public_trace u v (by
        rw [hu, hv]
        exact ⟨pc, sp, dst, left, right _ rfl, link⟩)
  | add leftBoundary =>
    cases y with
    | add rightBoundary =>
      exact BlsFp2Add.RISCV64.public_trace leftBoundary rightBoundary ⟨pc, sp, link, dst, left, right _ rfl⟩
  | subtract leftBoundary =>
    cases y with
    | subtract rightBoundary =>
      exact BlsFp2Sub.RISCV64.public_trace leftBoundary rightBoundary ⟨pc, sp, link, dst, left, right _ rfl⟩
  | twist leftBoundary =>
    cases y with
    | twist rightBoundary =>
      exact BlsFp2MulNr.RISCV64.public_trace leftBoundary rightBoundary ⟨pc, sp, left, dst, link⟩
  | add6 leftBoundary =>
    cases y with
    | add6 rightBoundary =>
      exact BlsFp6Add.RISCV64.public_trace leftBoundary rightBoundary ⟨pc, sp, link, dst, left, right _ rfl⟩
  | subtract6 leftBoundary =>
    cases y with
    | subtract6 rightBoundary =>
      exact BlsFp6Sub.RISCV64.public_trace leftBoundary rightBoundary ⟨pc, sp, link, dst, left, right _ rfl⟩
  | rotate6 leftBoundary runA =>
    cases y with
    | rotate6 rightBoundary runB =>
      exact BlsFp6MulV.RISCV64.public_trace leftBoundary rightBoundary ⟨pc, sp, left, dst, link⟩ runA runB

theorem stages_public {s t : CPU} (same : SamePublic s t)
    {sites : List (Site × Nat)} {beforeA beforeB : CPU} {e f : List (List Access)}
    (one : StagesTrace s beforeA sites e) (two : StagesTrace t beforeB sites f) : e = f := by
  induction one generalizing beforeB f with
  | nil => cases two; rfl
  | cons _ posA pcA certA dA subA _ ih =>
    cases two with
    | cons _ posB pcB certB dB subB tailB =>
      simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at certA certB
      have pos : posA = posB := Nat.add_right_cancel (certA.1.1.trans certB.1.1.symm)
      have pc := pcA.trans (by rw [pos, same.pc, ← pcB])
      rw [child_public same dA dB subA subB, ih tailB, dispatch_public _ _ pc]

private theorem leave_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations leave s = observations leave t := by
  have first := sized_phase_public restore_checks.2.2.1 (by decide +kernel) pc (by
    intro r h
    exact stack_public sp r (by change r ∈ [2#5] ++ [] at h; simpa using h))
  have endPC : (runDecoded restore s).pc = (runDecoded restore t).pc := by
    rw [linear_run_pc restore s (by decide +kernel), linear_run_pc restore t (by decide +kernel), pc]
  have last := sized_phase_public restore_checks.2.2.2 (by decide +kernel) endPC (none_public _ _)
  rw [show leave = restore ++ finish by decide +kernel, observations_append, observations_append, first, last]

theorem public_trace {baseA baseB : Addr} (a : Invocation baseA) (b : Invocation baseB)
    (same : SamePublic a.cpu b.cpu) {e f : List (List Access)}
    (one : Transcript a.cpu e) (two : Transcript b.cpu f) : e = f := by
  obtain ⟨s, bodyA, traceA, hereA, pA, rfl⟩ := one.trace
  obtain ⟨t, bodyB, traceB, hereB, pB, rfl⟩ := two.trace
  have pc : s.pc = t.pc := by rw [hereA, hereB, same.pc]
  have sp : s.reg 2#5 = t.reg 2#5 := by
    change s.reg (2 : Reg) = t.reg (2 : Reg)
    rw [pA.work, pB.work, same.layout]
  rw [capture_public same, stages_public same traceA traceB, leave_public pc sp]

end Crypto.BlsFp12MulLine.RISCV64
