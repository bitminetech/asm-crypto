import Proofs.AES128GCMAE.RISCVHashLayout
import Proofs.AES128GCMAE.RISCVHashArgs
import Proofs.AES128GCMAE.RISCVCiphertextRun

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded observations region_access_read)
open Crypto.HMACSHA256 (regionSlice)

theorem place_hash {base : Addr} (call : Invocation base) {before out : CPU} {r : Region} {resume : Nat}
    {pointer extent jump link : Addr} (args : HashArguments before out pointer extent jump link)
    (pc : before.pc + jump = hashBase base) (ra : before.pc + link = wrapperPC base resume)
    (stack : before.reg 2#5 = wrapperStack call.cpu) (work : WorkRegisters call.cpu before)
    (payload : before.reg 23#5 = (ciphertextPayload call).base) (source : pointer = r.base) (count : extent.toNat = r.bytes) :
    PlacedHash call r resume out := by
  refine ⟨args.pc.trans pc, args.ra.trans ra, args.stack.trans stack,
    args.accum.trans (congrArg (· + 768#64) stack), args.key.trans (congrArg (· + 704#64) stack),
    args.input.trans source, (congrArg BitVec.toNat args.bytes).trans count, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals rw [args.work _ (by decide)]
  exacts [work.iv, work.input, work.associated, work.output, work.count, payload]

private theorem associated_grants {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (work : WorkRegisters call.cpu s) : DataGrants associatedArgs s := by
  have fit : 24 ≤ call.aadExtent := by
    obtain ⟨header, _, _, total⟩ := call.aadLayout
    have := call.aadSize
    omega
  have grant (off : Nat) (fits : off + 8 ≤ 24) (aligned : off % 8 = 0) :
      (Access.read (s.reg 20#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [work.associated]
    exact region_access_read _ _ call.aadAccess.valid (fun p h => path.keeps_read p (call.aadAccess.bytes p h))
      off .double (by change off + 8 ≤ call.aadExtent; omega) call.aadAligned aligned
  simp only [associatedArgs, DataGrants]
  simpa (config := {decide := true}) only [scalar, jal, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, if_false, List.drop_succ_cons, List.drop_zero,
    List.all_cons, List.all_nil, Bool.and_true, true_and] using
    (And.intro (grant 8 (by decide) (by decide)) (And.intro (grant 16 (by decide) (by decide)) True.intro))

set_option maxRecDepth 11000 in
theorem associated_entry {base : Addr} (call : Invocation base) {entry s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (encrypted : CiphertextResult call entry s) :
    Serial base s (observations associatedArgs s) (runDecoded associatedArgs s) ∧
      PlacedHash call (aadPayload call) 0xf6 (runDecoded associatedArgs s) := by
  have args := associated_args_effect s
  have encoded := path.aad_encoding call
  refine ⟨wrapper_segment call path rv_hash_args.1 encrypted.returns (associated_grants call path encrypted.work),
    place_hash call args ?_ ?_ encrypted.stack encrypted.work encrypted.payload ?_ ?_⟩
  · rw [encrypted.returns]
    exact wrapper_pc_plus base 0xe0 0x13d0
  · rw [encrypted.returns]
    exact wrapper_pc_plus base 0xe0 22
  · rw [encrypted.work.associated]
    have offset := encoded.offset
    change s.mem.read64 (call.cpu.reg 13#5 + 8#64) = BitVec.ofNat 64 call.associated.offset at offset
    rw [offset]
    rfl
  · rw [encrypted.work.associated]
    have count := encoded.count
    change s.mem.read64 (call.cpu.reg 13#5 + 16#64) = BitVec.ofNat 64 call.associated.bytes.size at count
    have bound : call.associated.bytes.size < 2 ^ 64 := by
      have max := call.aadAccess.valid
      change (call.cpu.reg 13#5).toNat + call.aadExtent ≤ 2 ^ 64 at max
      obtain ⟨header, _, _, bytes⟩ := call.aadLayout
      have fits := call.aadSize
      omega
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    rfl

set_option maxRecDepth 11000 in
theorem authentication_entry {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (pc : s.pc = wrapperPC base 0xf6) (stack : s.reg 2#5 = wrapperStack call.cpu)
    (work : WorkRegisters call.cpu s) (payload : s.reg 23#5 = (ciphertextPayload call).base) :
    Serial base s (observations authenticationArgs s) (runDecoded authenticationArgs s) ∧
      PlacedHash call (ciphertextPayload call) 0x102 (runDecoded authenticationArgs s) := by
  have args := authentication_args_effect s
  refine ⟨wrapper_segment call path rv_hash_args.2 pc (by exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩),
    place_hash call args ?_ ?_ stack work payload payload work.count_nat⟩
  · rw [pc]
    exact wrapper_pc_plus base 0xf6 0x13ba
  · rw [pc]
    exact wrapper_pc_plus base 0xf6 12

end Crypto.AES128GCMAE.RISCV64
