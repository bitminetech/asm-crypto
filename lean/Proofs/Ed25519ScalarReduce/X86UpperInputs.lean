import Proofs.Ed25519ScalarReduce.X86UpperGeometry

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open X86
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.ScalarReduce.ARM64 (modulusLimbs order_words radix_cubed_words)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.X86_64 (readLimbs)

private theorem Invocation.readonly_pool {base : Val} (call : Invocation base) (p : Val)
    (here : (poolRegion base).Contains p) : ¬ call.authority.writable p := by
  intro canWrite
  have exclusive := call.permissions.write p canWrite
  rcases exclusive with stack | output
  · exact call.scratchPool p ⟨stack, here⟩
  · exact call.outputPool p ⟨output, here⟩

theorem Invocation.pool_word_after {base : Val} (call : Invocation base) {s : Cpu} {events}
    (path : LinkedRun base call.authority call.cpu events s) (i : Fin 17) :
    s.mem.readSize .q ((poolRegion base).base + BitVec.ofNat 64 (8 * i.val)) = BitVec.ofNat 64 modulusWords[i.val]! := by
  refine Eq.trans ?_ (call.poolWords i)
  apply Mem.readN_congr
  intro j bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have here := caller_region_contains_offset _ call.pool.extent (8 * i.val + j) (by
    change 8 * i.val + j < 136
    change j < 8 at bound
    have := i.isLt
    omega)
  exact path.keeps_unwritable _ (call.readonly_pool _ here)

theorem Invocation.pool_limbs_after {base : Val} (call : Invocation base) {s : Cpu} {events}
    (path : LinkedRun base call.authority call.cpu events s) (i : Nat) (fits : i + 4 ≤ 17) :
    readLimbs s.mem ((poolRegion base).base + BitVec.ofNat 64 (8 * i)) = modulusLimbs i := by
  let basePtr := (poolRegion base).base + BitVec.ofNat 64 (8 * i)
  have word (j : Nat) (h : j < 4) :
      s.mem.readSize .q (basePtr + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 modulusWords[i + j]! := by
    have address : basePtr + BitVec.ofNat 64 (8 * j) = (poolRegion base).base + BitVec.ofNat 64 (8 * (i + j)) := by
      rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [address]
    exact call.pool_word_after path ⟨i + j, by omega⟩
  have w0 : s.mem.readSize .q basePtr = BitVec.ofNat 64 modulusWords[i]! := by
    have step := word 0 (by decide)
    change s.mem.readSize .q (basePtr + 0#64) = BitVec.ofNat 64 modulusWords[i + 0]! at step
    simpa only [BitVec.add_zero, Nat.add_zero] using step
  have w1 : s.mem.readSize .q (basePtr + 8#64) = BitVec.ofNat 64 modulusWords[i + 1]! := word 1 (by decide)
  have w2 : s.mem.readSize .q (basePtr + 16#64) = BitVec.ofNat 64 modulusWords[i + 2]! := word 2 (by decide)
  have w3 : s.mem.readSize .q (basePtr + 24#64) = BitVec.ofNat 64 modulusWords[i + 3]! := word 3 (by decide)
  change readLimbs s.mem basePtr = _
  simp only [readLimbs, w0, w1, w2, w3, modulusLimbs, Nat.reduceAdd]

theorem Invocation.modulus_limbs_after {base : Val} (call : Invocation base) {s : Cpu} {events}
    (path : LinkedRun base call.authority call.cpu events s) :
    readLimbs s.mem (poolRegion base).base = modulusLimbs 0 := by
  have binds := call.pool_limbs_after path 0 (by decide)
  change readLimbs s.mem ((poolRegion base).base + 0#64) = _ at binds
  rw [BitVec.add_zero] at binds
  exact binds

theorem Invocation.modulus_after {base : Val} (call : Invocation base) {s : Cpu} {events}
    (path : LinkedRun base call.authority call.cpu events s) :
    Modulus (readLimbs s.mem (poolRegion base).base).value
      (s.mem.readSize .q ((poolRegion base).base + 32#64)).toNat := by
  have inv : s.mem.readSize .q ((poolRegion base).base + 32#64) = BitVec.ofNat 64 modulusWords[4]! :=
    call.pool_word_after path 4
  rw [call.modulus_limbs_after path, inv]
  exact modulus_valid

theorem Invocation.upper_operand_bound {base : Val} (call : Invocation base) {s : Cpu} {events}
    (path : LinkedRun base call.authority call.cpu events s) :
    (readLimbs s.mem ((poolRegion base).base + 104#64)).value < (readLimbs s.mem (poolRegion base).base).value := by
  have right : readLimbs s.mem ((poolRegion base).base + 104#64) = modulusLimbs 13 :=
    call.pool_limbs_after path 13 (by decide)
  rw [right, call.modulus_limbs_after path]
  decide +kernel

private theorem Invocation.upper_link {base : Val} (call : Invocation base) (args : UpperArguments base call.cpu) :
    canonical ((upperEntry base call.cpu).mem.readSize .q ((upperEntry base call.cpu).regs.get .rsp)) = true := by
  have slot := Site.upperProduct.resume_word base (beforeUpper base call.cpu)
  have addr : (beforeUpper base call.cpu).rip + 5#64 = base + BitVec.ofNat 64 139 := by
    rw [args.cursor]
    change base + 134#64 + 5#64 = base + 139#64
    bv_omega
  exact (congrArg canonical (slot.trans addr)).trans
    ((call.code_rights .entry).code 139 (by change 139 < byteLength image; decide +kernel)).1

def Invocation.upper_child {base : Val} (call : Invocation base) (args : UpperArguments base call.cpu)
    {events} (path : LinkedRun base call.authority call.cpu events (upperEntry base call.cpu)) :
    ScalarMul.X86_64.Invocation (Text.multiply.address base) :=
  call.internal_product (upperEntry base call.cpu) (call.upper_geometry args)
    (by decide) (by decide) (by decide) (by decide) rfl
    ((Site.upperProduct.call_state base (beforeUpper base call.cpu)).2.2.2.2.trans args.live)
    (path.keeps_code (call.code_rights .multiply) (call.code .multiply)) (call.upper_alignment args)
    (call.upper_link args) (call.modulus_after path) (call.upper_operand_bound path)

end Crypto.Ed25519.ScalarReduce.X86_64
