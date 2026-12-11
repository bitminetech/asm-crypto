import Proofs.BlsFpFromBytes64.RISCVMulFootprints
import Proofs.BlsFpFromBytes64.RISCVSharedMemory
import Proofs.BlsFpFromBytes64.RISCVInitialPath

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult Inputs)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.Poly1305.RISCV64 (execute)

structure MultiplyPath {base : Addr} (c : Invocation base) (i : Stage) (s u v : CPU)
    (words : Words) : Prop where
  call : Entered i base s u
  native : SerialResult u v words
  input : Inputs u
  pc : v.pc = base + BitVec.ofNat 64 (i.callOffset + 4)
  pointers : Pointers c.cpu v
  value : words.value = Crypto.BlsFpMul.referenceValue
    (readLimbs u.mem (childLeft c.cpu i).base).value
    (readLimbs u.mem (childRight base c.cpu i).base).value

theorem resume_aligned {base : Addr} (c : Invocation base) (i : Stage) :
    (base + BitVec.ofNat 64 (i.callOffset + 4)).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod _ _ 2, c.baseAligned]
  cases i <;> rfl

def multiplyTrace (i : Stage) (s : CPU) : List (List Access) :=
  observations (callCode i) s ++ observations montgomeryCode (entered i s)

attribute [local irreducible] entered execute

set_option maxRecDepth 13000 in
set_option maxHeartbeats 5500000 in
theorem multiply_path {base : Addr} (c : Invocation base) (i : Stage) (isMul : i.callee = .mul)
    {s : CPU} {past : List (List Access)} (prior : Path c.cpu c.cpu past s)
    (ptr : Pointers c.cpu s) (pc : s.pc = base + BitVec.ofNat 64 i.setupOffset) :
    let u := entered i s
    let v := execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode u
    ∃ words, Path c.cpu s (multiplyTrace i s) v ∧ MultiplyPath c i s u v words := by
  let u := entered i s
  let v := execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode u
  have placed := original_placed c
  have head := call_path (prior.keeps_placed placed) i (by rw [c.pc]; exact pc)
  have call := entered_effect i base s pc
  have through := prior.append head
  have pool := (keep_table_limbs c through .mulModulus).trans c.mulModulus
  have inverse := (keep_table_word c through .mulModulus 48 (by change 56 ≤ 56; decide)).trans c.mulInverse
  have rhs : (readLimbs u.mem (childRight base c.cpu i).base).value < modulus := by
    cases i
    · change (readLimbs u.mem (tableRegion base .radixSquared).base).value < modulus
      rw [keep_table_limbs c through]
      change (Crypto.BlsFpSub.RISCV64.readLimbs c.cpu.mem (tableRegion base .radixSquared).base).value < modulus
      rw [c.squaredValue]
      decide +kernel
    · change (readLimbs u.mem (tableRegion base .radixCubed).base).value < modulus
      rw [keep_table_limbs c through]
      change (Crypto.BlsFpSub.RISCV64.readLimbs c.cpu.mem (tableRegion base .radixCubed).base).value < modulus
      rw [c.cubedValue]
      decide +kernel
    · cases isMul
  have input := child_multiply_inputs c ptr call isMul pool inverse rhs
  have atMul : u.pc = Image.mul.addr c.cpu := by
    rw [call.code, isMul, Image.addr, c.pc]
  obtain ⟨words, run, serial⟩ := execute_montgomery (through.keeps_placed placed) atMul input
    (multiply_grants c through ptr call isMul)
  have dest := Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved u v words (mul_footprints c ptr call isMul) serial (9,1)
    (by decide +kernel)
  have ret : v.pc = base + BitVec.ofNat 64 (i.callOffset + 4) := by
    rw [serial.pc, call.link]
    exact Crypto.Poly1305.RISCV64.align_link _ (resume_aligned c i)
  exact ⟨words, head.append run, ⟨call, serial, input, ret,
    ⟨serial.stack.trans (call.stack.trans ptr.stack), dest.trans (call.saved.trans ptr.destination)⟩,
    child_multiply_value c ptr call serial⟩⟩

end Crypto.BlsFpFromBytes64.RISCV64
