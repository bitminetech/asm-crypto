import Proofs.BlsFp2SignBit.RISCVStandardPath

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def SamePublic {base : Addr} (a b : Invocation base) : Prop :=
  a.cpu.reg 2#5 = b.cpu.reg 2#5 ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.cons_append, observations, ih, execute, List.foldl_cons]

private theorem first_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    observations firstTransfer a.cpu = observations firstTransfer b.cpu := by
  have check : (publicPath firstTransfer [0#5, 2#5]).isSome = true := by decide +kernel
  obtain ⟨_, cert⟩ := Option.isSome_iff_exists.mp check
  refine (public_path cert ⟨a.pc.trans b.pc.symm, ?_⟩).1
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (Crypto.RISCV64.reg_zero a.cpu).trans (Crypto.RISCV64.reg_zero b.cpu).symm
  · exact same.1

private theorem second_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} (l : AfterFirst a s) (r : AfterFirst b t) :
    observations secondTransfer s = observations secondTransfer t := by
  have check : (publicPath secondTransfer [0#5, 2#5, 18#5]).isSome = true := by decide +kernel
  obtain ⟨_, cert⟩ := Option.isSome_iff_exists.mp check
  refine (public_path cert ⟨l.pc.trans r.pc.symm, ?_⟩).1
  intro reg member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
  · exact l.stack.trans ((congrArg (· - 128#64) same.1).trans r.stack.symm)
  · exact l.input.trans (same.2.1.trans r.input.symm)

private theorem child_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} {upper : Bool} (g : ChildPoint a upper s) (h : ChildPoint b upper t) :
    Crypto.BlsFpSignBit.RISCV64.StandardCall.SamePublic g.invocation h.invocation := by
  refine ⟨?_, ?_, ?_, g.link.trans h.link.symm⟩
  · change s.reg 2#5 = t.reg 2#5
    rw [g.sp, h.sp, frameBase, frameBase, same.1]
  · change s.reg 10#5 = t.reg 10#5
    rw [g.input, h.input]
    simp only [coefficient, Crypto.HMACSHA256.regionSlice, same.2.1]
  · change s.reg 11#5 = t.reg 11#5
    rw [g.output, h.output, component_output_location, component_output_location, same.1]

def publicTail := prepareFold ++ (foldCode 6 ++ (selectSign ++ restore.dropLast))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
private theorem tail_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} (l : BeforeSelect a s) (r : BeforeSelect b t)
    {p₁ l₁ q₁ r₁ p₂ l₂ q₂ r₂ : List (List Access)}
    (left : TailReplay base s p₁ l₁ q₁ r₁) (right : TailReplay base t p₂ l₂ q₂ r₂) :
    p₁ ++ l₁ ++ q₁ ++ r₁ = p₂ ++ l₂ ++ q₂ ++ r₂ := by
  have cert : (publicPath publicTail [0#5, 2#5, 9#5, 18#5]).isSome = true := by decide +kernel
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp cert
  have flow : PublicFlow [0#5, 2#5, 9#5, 18#5] s t := by
    refine ⟨l.pc.trans r.pc.symm, ?_⟩
    intro reg member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
    · exact l.stack.trans ((congrArg (· - 128#64) same.1).trans r.stack.symm)
    · exact l.output.trans (same.2.2.1.trans r.output.symm)
    · exact l.input.trans (same.2.1.trans r.input.symm)
  have trace := public_path checked flow
  let ret := scalar .ret 2
  have shape : restore = restore.dropLast ++ [ret] := by decide +kernel
  have term (s : CPU) : observations [ret] s = [[.fetch s.pc 2]] := rfl
  have total : observations (publicTail ++ [ret]) s = observations (publicTail ++ [ret]) t := by
    rw [observations_append, observations_append, trace.1, term, term, trace.2.pc]
  rw [left.start.observations_eq, left.scan.observations_eq, left.choose.observations_eq, left.restore.observations_eq,
    right.start.observations_eq, right.scan.observations_eq, right.choose.observations_eq, right.restore.observations_eq]
  have expanded : publicTail ++ [ret] = prepareFold ++ (foldCode 6 ++ (selectSign ++ restore)) := by
    unfold publicTail
    simp only [List.append_assoc, ← shape]
  rw [expanded] at total
  simpa only [observations_append, reduced, selected, execute_append, List.append_assoc] using total

theorem public_trace {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t u v : CPU} {x₁ y₁ p₁ l₁ q₁ r₁ x₂ y₂ p₂ l₂ q₂ r₂ : List (List Access)}
    (left : Path a s t x₁ y₁ p₁ l₁ q₁ r₁) (right : Path b u v x₂ y₂ p₂ l₂ q₂ r₂) :
    events a s x₁ y₁ p₁ l₁ q₁ r₁ = events b u x₂ y₂ p₂ l₂ q₂ r₂ := by
  have first := left.firstTrace.same_public (child_public same left.first right.first) right.firstTrace
  have second := left.secondTrace.same_public (child_public same left.second right.second) right.secondTrace
  rw [events, events, first_observations same, first, second_observations same left.middleReady right.middleReady,
    second, tail_observations same left.tailReady right.tailReady left.tail right.tail]

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
