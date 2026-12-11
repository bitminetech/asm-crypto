import Proofs.KzgFrFromU64.RISCVResult
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Kzg.FrFromU64.RISCV64

open Crypto.Baseline
open Crypto.BlsFp6Mul.RISCV64
  (restrictMem restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Kzg.FrMul.RISCV64 (SerialResult)

def SamePublic {base : Addr}
    (a : Invocation base) (b : Invocation base) : Prop :=
  a.cpu.reg 2#5 = b.cpu.reg 2#5 ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧
    (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

theorem first_trace {base : Addr}
    {a : Invocation base} {b : Invocation base} (same : SamePublic a b) :
    observations transfer a.cpu = observations transfer b.cpu := by
  have checked : (publicPath transfer [0#5, 1#5, 2#5, 10#5, 11#5]).isSome = true := by decide +kernel
  obtain ⟨last, cert⟩ := Option.isSome_iff_exists.mp checked
  have start : PublicFlow [0#5, 1#5, 2#5, 10#5, 11#5] a.cpu b.cpu := by
    refine ⟨a.pc.trans b.pc.symm, ?_⟩
    intro i used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero a.cpu).trans (Crypto.RISCV64.reg_zero b.cpu).symm
    · exact same.2.2.2
    · exact same.1
    · exact same.2.2.1
    · exact same.2.1
  exact (public_path cert start).1

theorem mul_trace {base : Addr}
    {a : Invocation base} {b : Invocation base} (same : SamePublic a b) :
    observations Crypto.Kzg.FrMul.RISCV64.program (called a.cpu) =
      observations Crypto.Kzg.FrMul.RISCV64.program (called b.cpu) := by
  have one := prepared a
  have two := prepared b
  have stack : frameBase a.cpu = frameBase b.cpu := congrArg (· - 144#64) same.1
  apply Crypto.Kzg.FrMul.RISCV64.public_trace
  refine ⟨one.pc.trans two.pc.symm, ?_⟩
  intro i used
  simp only [Crypto.Kzg.FrMul.RISCV64.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl
  · exact one.link.trans two.link.symm
  · exact one.sp.trans (stack.trans two.sp.symm)
  · exact one.left.trans (stack.trans two.left.symm)
  · exact one.right.trans two.right.symm
  · exact one.output.trans (same.2.1.trans two.output.symm)

private theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons head rest ih => simp only [observations, List.cons_append, ih, execute, List.foldl_cons]

theorem tail_trace (s t : CPU) (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations afterCall s = observations afterCall t := by
  let body := zeroStatus :: (restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 144) 2])
  let ret := scalar .ret 2
  have split : afterCall = body ++ [ret] := by
    simp only [body, ret, afterCall, epilogue, restoreLoads, List.cons_append, List.append_assoc, List.nil_append]
  have check : (publicPath body [2#5]).isSome = true := by decide +kernel
  obtain ⟨out, cert⟩ := Option.isSome_iff_exists.mp check
  have start : PublicFlow [2#5] s t := ⟨pc, fun r member => List.mem_singleton.mp member ▸ stack⟩
  have final := public_path cert start
  rw [split, observations_append body [ret] s, observations_append body [ret] t, final.1]
  have event (u : CPU) : observations [ret] u = [[.fetch u.pc 2]] := rfl
  rw [event, event, final.2.pc]

theorem same_trace {base : Addr}
    {a : Invocation base} {b : Invocation base} (same : SamePublic a b)
    {a₀ a₁ a₂ b₀ b₁ b₂ : List (List Access)} (left : Path a a₀ a₁ a₂) (right : Path b b₀ b₁ b₂) :
    a₀ ++ a₁ ++ a₂ = b₀ ++ b₁ ++ b₂ := by
  have pre := left.wrapper.observations_eq.trans ((first_trace same).trans right.wrapper.observations_eq.symm)
  have mul := left.inner.observations_eq.trans ((mul_trace same).trans right.inner.observations_eq.symm)
  obtain ⟨wa, ma⟩ := a.native_mul
  obtain ⟨wb, mb⟩ := b.native_mul
  have cpc := (a.mul_pc wa ma).trans (b.mul_pc wb mb).symm
  have stack : (multiplied a.cpu).reg 2#5 = (multiplied b.cpu).reg 2#5 :=
    ma.stack.trans ((prepared a).sp.trans ((congrArg (· - 144#64) same.1).trans
      ((prepared b).sp.symm.trans mb.stack.symm)))
  have post := left.tail.observations_eq.trans ((tail_trace _ _ cpc stack).trans right.tail.observations_eq.symm)
  rw [pre, mul, post]

def stepBound : Nat := transfer.length + Crypto.Kzg.FrMul.RISCV64.program.length + afterCall.length

private noncomputable def borrowedCPU {base : Addr} (c : Invocation base) : CPU :=
  c.cpu.write (restrictMem (scope base c.cpu) c.cpu.mem)

private theorem restrict_read_byte {m : Crypto.RISCV64.Memory} {sc : BorrowScope} {p : Addr}
    (held : sc.protected p) (allowed : m.canRead p 1 = true) :
    (restrictMem sc m).canRead p 1 = true :=
  (restricted_read (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using held)).trans allowed

private theorem restrict_write_byte {m : Crypto.RISCV64.Memory} {sc : BorrowScope} {p : Addr}
    (held : sc.exclusive p) (allowed : m.canWrite p 1 = true) :
    (restrictMem sc m).canWrite p 1 = true :=
  (restricted_write (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using held)).trans allowed

private noncomputable def borrowedCall {base : Addr} (c : Invocation base) : Invocation base :=
  { c with
    cpu := borrowedCPU c
    image := by
      intro i
      have readback : (fun p => UInt8.ofBitVec ((borrowedCPU c).mem.read8 p)) =
          (fun p => UInt8.ofBitVec (c.cpu.mem.read8 p)) := by
        funext p
        change UInt8.ofBitVec ((restrictMem (scope base c.cpu) c.cpu.mem).read8 p) = _
        rw [restricted_read8]
      unfold Crypto.Poly1305.RISCV64.loaded
      rw [readback]
      exact c.image i
    executable := fun i => (restricted_exec (c.image_held i)).trans (c.executable i)
    readInput := fun p h => restrict_read_byte (sc := scope base c.cpu)
      (.inl (.inr (.inr (.inr h)))) (c.readInput p h)
    readRadix := fun p h => restrict_read_byte (sc := scope base c.cpu)
      (.inl (.inr (.inr (.inl h)))) (c.readRadix p h)
    readConstants := fun p h => restrict_read_byte (sc := scope base c.cpu)
      (.inl (.inr (.inl h))) (c.readConstants p h)
    readStack := fun p h => restrict_read_byte (sc := scope base c.cpu) (.inr (.inr h)) (c.readStack p h)
    writeStack := fun p h => restrict_write_byte (sc := scope base c.cpu) (.inr h) (c.writeStack p h)
    writeOutput := fun p h => restrict_write_byte (sc := scope base c.cpu) (.inl h) (c.writeOutput p h)
    radix := by simpa only [borrowedCPU, CPU.write, Crypto.P256.ModAdd.RISCV64.readLimbs, restricted_read64] using c.radix
    constants := by simpa only [borrowedCPU, CPU.write, Crypto.P256.ModAdd.RISCV64.readLimbs, restricted_read64] using c.constants
    inverse := by simpa only [borrowedCPU, CPU.write, restricted_read64] using c.inverse }

private theorem borrowed_public {base : Addr} (c : Invocation base) : SamePublic c (borrowedCall c) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem run_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d, Path c a b d ∧
      let seen := a ++ b ++ d
      SailExecution c env seen out ∧ seen.length ≤ stepBound ∧ Result c out.1 ∧
      ∀ e ∈ seen, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
  obtain ⟨w, returned⟩ := c.native_mul
  obtain ⟨a, b, d, path⟩ := native_path c w returned
  obtain ⟨viewWords, viewResult⟩ := (borrowedCall c).native_mul
  obtain ⟨_, _, _, view⟩ := native_path (borrowedCall c) viewWords viewResult
  have allowed : ∀ e ∈ a ++ b ++ d, ∀ item ∈ e, CallAccess (scope base c.cpu) (memoryEvent item) := by
    rw [same_trace (borrowed_public c) path view]
    exact view.allowed (restricted_scope (scope base c.cpu) c.cpu.mem)
  obtain ⟨out, native, agrees⟩ := path.scheduled env allowed
  have bound : (a ++ b ++ d).length ≤ stepBound := by
    simp only [List.length_append, path.wrapper.event_count, path.inner.event_count, path.tail.event_count, stepBound, Nat.le_refl]
  exact ⟨out, a, b, d, path, native, bound, result_of_schedule c path returned agrees, allowed⟩

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => Result c out.1
  stepBound := fun _ => stepBound
  scheduled := SailExecution
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace kzg_fr_from_u64

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out, a, b, d, _, native, bound, result, allowed⟩ := run_call c env
    refine ⟨out, a ++ b ++ d, native, bound, result, ?_⟩
    intro e seen access member
    obtain ⟨actual, real, rfl⟩ := List.mem_map.mp member
    exact allowed e seen actual real
  · intro base a b envA envB same profile
    obtain ⟨outA, a₀, a₁, a₂, left, nativeA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, b₀, b₁, b₂, right, nativeB, _, _, _⟩ := run_call b envB
    rw [← same_trace same left right] at nativeB
    exact ⟨outA, outB, _, _, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩

#print axioms equal

end kzg_fr_from_u64
end Crypto.Kzg.FrFromU64.RISCV64
