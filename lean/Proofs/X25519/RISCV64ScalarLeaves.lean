import Proofs.X25519.RISCV64PreparedCall
import Proofs.X25519.ARM64FieldImage
import Proofs.Ed25519Add.RISCV64Result
import Proofs.Ed25519Add.RISCV64Replay
import Proofs.Ed25519Sub.RISCV64Result
import Proofs.Ed25519Sub.RISCV64Replay
import Proofs.X25519MulA24.RISCV64Replay

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Add (Words addLimbs addCarry38)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.Curve25519Sub (subLimbs subBorrow38)
open Crypto.X25519.MulA24 (result)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.Poly1305.RISCV64 (execute)

def fieldImage (s : CPU) : FieldImage := ARM64.fieldImage s.mem (s.reg 2)

def holdsWorkRegister (r : Reg) : Prop := r ∈ ([2, 8, 9, 18, 19, 20, 21] : List Reg)

structure ScalarLeaves (base : Addr) (i : Fin 24) (job : Work) (s out : CPU) : Prop where
  output : ∃ w : Words, job.returned (fieldImage s) w.bytes ∧
    out.mem = storeWords s.mem (s.reg 2 + BitVec.ofNat 64 job.target.offset) w
  ret : out.pc = (base + BitVec.ofNat 64 (callOffset i) + 4) &&& ~~~(1#64)
  saved : ∀ r, holdsWorkRegister r → out.reg r = (called i s).reg r

private theorem field_bytes {base : Addr} {s : CPU} {i : Fin 24} (args : CallEffect base i s)
    (j : Nat) (slot : Slot) (h : (argumentsAt i).localSlots[j]? = some slot) :
    (readWords (called i s).mem ((called i s).reg (BitVec.ofNat 5 (10 + j)))).bytes = fieldImage s slot := by
  rw [args.arguments j slot h, args.memory]
  rfl

theorem scalar_add {base : Addr} {s : CPU} {i : Fin 24} (args : CallEffect base i s)
    (dst a b : Slot) (plan : argumentsAt i = workArguments (.add dst a b)) :
    ScalarLeaves base i (.add dst a b) s
      (execute Crypto.Ed25519.Add.RISCV64.program (called i s)) := by
  let c := called i s
  obtain ⟨memory, ret, _, arithmetic⟩ := Crypto.Ed25519.Add.RISCV64.serial c
  have dstPointer := args.arguments 2 dst (by rw [plan]; rfl)
  have left := field_bytes args 0 a (by rw [plan]; rfl)
  have right := field_bytes args 1 b (by rw [plan]; rfl)
  let answer := (addCarry38 (addCarry38 (addLimbs (memoryWords c (c.reg 10)) (memoryWords c (c.reg 11))))).1
  refine ⟨⟨answer, ?_, ?_⟩, ret.trans (congrArg (fun p : Addr => p &&& ~~~1#64) args.link), ?_⟩
  · change Crypto.X25519.Add.RepresentsSum (fieldImage s a) (fieldImage s b) _
    rw [← left, ← right]
    exact arithmetic
  · change _ = storeWords s.mem (s.reg 2 + BitVec.ofNat 64 dst.offset) answer
    rw [← show c.reg 12 = _ from dstPointer, ← show c.mem = s.mem from args.memory]
    exact memory
  · intro r held
    apply Crypto.Ed25519.Add.RISCV64.native_registers
    simp only [holdsWorkRegister, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem scalar_sub {base : Addr} {s : CPU} {i : Fin 24} (args : CallEffect base i s)
    (dst a b : Slot) (plan : argumentsAt i = workArguments (.sub dst a b)) :
    ScalarLeaves base i (.sub dst a b) s
      (execute Crypto.Ed25519.Sub.RISCV64.program (called i s)) := by
  let c := called i s
  obtain ⟨memory, ret, _, arithmetic⟩ := Crypto.Ed25519.Sub.RISCV64.serial c
  have dstPointer := args.arguments 2 dst (by rw [plan]; rfl)
  have left := field_bytes args 0 a (by rw [plan]; rfl)
  have right := field_bytes args 1 b (by rw [plan]; rfl)
  let answer := (subBorrow38 (subBorrow38 (subLimbs (memoryWords c (c.reg 10)) (memoryWords c (c.reg 11))))).1
  refine ⟨⟨answer, ?_, ?_⟩, ret.trans (congrArg (fun p : Addr => p &&& ~~~1#64) args.link), ?_⟩
  · change Crypto.Reference.Curve25519Sub.RepresentsDifference (fieldImage s a) (fieldImage s b) _
    rw [← left, ← right]
    exact arithmetic
  · change _ = storeWords s.mem (s.reg 2 + BitVec.ofNat 64 dst.offset) answer
    rw [← show c.reg 12 = _ from dstPointer, ← show c.mem = s.mem from args.memory]
    exact memory
  · intro r held
    apply Crypto.Ed25519.Sub.RISCV64.native_registers
    simp only [holdsWorkRegister, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem scalar_scale {base : Addr} {s : CPU} {i : Fin 24} (args : CallEffect base i s)
    (dst a : Slot) (plan : argumentsAt i = workArguments (.scale dst a)) :
    ScalarLeaves base i (.scale dst a) s
      (execute Crypto.X25519.MulA24.RISCV64.program (called i s)) := by
  let c := called i s
  obtain ⟨memory, ret, _, arithmetic⟩ := Crypto.X25519.MulA24.RISCV64.serial c
  have dstPointer := args.arguments 1 dst (by rw [plan]; rfl)
  have left := field_bytes args 0 a (by rw [plan]; rfl)
  let answer := result (memoryWords c (c.reg 10))
  refine ⟨⟨answer, ?_, ?_⟩, ret.trans (congrArg (fun p : Addr => p &&& ~~~1#64) args.link), ?_⟩
  · change Crypto.X25519.MulA24.RepresentsScale (fieldImage s a) _
    rw [← left]
    exact arithmetic
  · change _ = storeWords s.mem (s.reg 2 + BitVec.ofNat 64 dst.offset) answer
    rw [← show c.reg 11 = _ from dstPointer, ← show c.mem = s.mem from args.memory]
    exact memory
  · intro r held
    apply Crypto.X25519.MulA24.RISCV64.native_registers
    simp only [holdsWorkRegister, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Crypto.X25519.Ladder.RISCV64
