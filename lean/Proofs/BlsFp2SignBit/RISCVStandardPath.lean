import Proofs.BlsFp2SignBit.RISCVStandardTail

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Poly1305.RISCV64 (observations execute Replay Op)
open Crypto.X25519.Add.RISCV64 (execute_append)

variable {base : Addr} (c : Invocation base)

def events (middle : CPU) (firstSign secondSign p l q r : List (List Access)) :=
  observations firstTransfer c.cpu ++ firstSign ++ observations secondTransfer middle ++ secondSign ++ (p ++ l ++ q ++ r)

structure Path (c : Invocation base) (middle beforeTail : CPU)
    (firstSign secondSign prep loop select exit : List (List Access)) : Prop where
  first : ChildPoint c false (calledFirst c)
  second : ChildPoint c true (calledSecond c middle)
  firstTrace : ComponentTrace first firstSign
  secondTrace : ComponentTrace second secondSign
  middleReady : AfterFirst c middle
  tailReady : BeforeSelect c beforeTail
  tail : TailReplay base beforeTail prep loop select exit
  result : TailResult c (finished beforeTail)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), (finished beforeTail).reg r = c.cpu.reg r
  replay : LinkedRun base c.cpu (events c middle firstSign secondSign prep loop select exit) (finished beforeTail)

private theorem first_fixed (c : Invocation base) (reg : Reg) (member : reg ∈ ([3#5, 4#5] : List Reg)) :
    (calledFirst c).reg reg = c.cpu.reg reg := by
  have holds (r : Reg) (s : CPU) (code : List Op) (tested : ∀ op ∈ code, op.target ≠ some r) :
      (execute code s).reg r = s.reg r := by
    induction code generalizing s with
    | nil => rfl
    | cons op tail ih =>
      exact (ih (op.step s) (fun i hi => tested i (List.mem_cons_of_mem _ hi))).trans
        (op.keeps_register s r (tested _ List.mem_cons_self))
  have check : ∀ r ∈ ([3#5, 4#5] : List Reg), ∀ i ∈ firstTransfer, i.target ≠ some r := by decide +kernel
  rw [← first_effect c]
  exact holds reg c.cpu _ (check _ member)

private theorem second_fixed {s : CPU} (_ : AfterFirst c s) (reg : Reg) (member : reg ∈ ([3#5, 4#5] : List Reg)) :
    (calledSecond c s).reg reg = s.reg reg := by
  rw [second_register]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp (config := {decide := true}) [Crypto.RISCV64.reg_put]

private theorem tail_fixed {t : CPU} {p l q r : List (List Access)} (tail : TailReplay base t p l q r)
    (reg : Reg) (held : reg ∈ ([3#5, 4#5] : List Reg)) : (finished t).reg reg = t.reg reg := by
  have tested : ∀ r ∈ ([3#5, 4#5] : List Reg), ∀ op ∈ prepareFold ++ foldCode 6 ++ selectSign ++ restore,
      op.target ≠ some r := by decide +kernel
  exact (tail.restore.keeps_register reg (fun op seen => tested _ held op (by simp [seen]))).trans
    ((tail.choose.keeps_register reg (fun op seen => tested _ held op (by simp [seen]))).trans
      ((tail.scan.keeps_register reg (fun op seen => tested _ held op (by simp [seen]))).trans
        (tail.start.keeps_register reg (fun op seen => tested _ held op (by simp [seen])))))

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7500000 in
theorem native_path : ∃ s t a b p l q r, Path c s t a b p l q r := by
  obtain ⟨_, start, firstPoint, rfl⟩ := first_path c
  obtain ⟨s, a, left, resultA, traceA⟩ := firstPoint.native
  have middle := first_returns resultA
  obtain ⟨_, between, secondPoint, rfl⟩ := second_path (start.append left) middle
  obtain ⟨t, b, right, resultB, traceB⟩ := secondPoint.native
  have mid := (start.append left).append between
  have ready := second_returns middle resultA resultB start mid
  have prior := mid.append right
  have saved := final_saved resultA resultB (select_facts prior ready)
  obtain ⟨p, l, q, r, tail, result⟩ := tail_native prior ready saved
  have fixed (reg : Reg) (member : reg ∈ ([3#5, 4#5] : List Reg)) :=
    (tail_fixed tail reg member).trans ((resultB.fixed reg member).trans
      ((second_fixed c middle reg member).trans ((resultA.fixed reg member).trans (first_fixed c reg member))))
  exact ⟨s, t, a, b, p, l, q, r, ⟨firstPoint, secondPoint, traceA, traceB, middle, ready, tail, result, fixed,
    by simpa only [events, List.append_assoc] using prior.append tail.linked⟩⟩

def stepBound : Nat := firstTransfer.length + secondTransfer.length + prepareFold.length + (foldCode 6).length +
  selectSign.length + restore.length + 2 * Crypto.BlsFpSignBit.RISCV64.StandardCall.stepBound

private theorem count_obs (code : List Op) (s : CPU) : (observations code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

theorem Path.length_le {s t : CPU} {a b p l q r : List (List Access)} (proof : Path c s t a b p l q r) :
    (events c s a b p l q r).length ≤ stepBound := by
  have a := proof.firstTrace.length_le
  have b := proof.secondTrace.length_le
  simp only [events, List.length_append, count_obs, proof.tail.start.event_count, proof.tail.scan.event_count,
    proof.tail.choose.event_count, proof.tail.restore.event_count, stepBound]
  omega

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
