import Proofs.AES128GCMAE.RISCVWritebackCode
import Proofs.AES128GCMAE.RISCVCiphertextGeometry
import Proofs.AES128GCMAE.RISCVInitialGrants

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access Width)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded region_access_read region_access_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Reference (gcmRequired)

def tagRegion {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) (24 + call.plaintext.bytes.size) 16

theorem tag_geometry {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    (tagRegion call).Valid ∧ ∀ p, (tagRegion call).Contains p → (outputBuffer call.cpu call.outputExtent).Contains p := by
  have fit : 24 + call.plaintext.bytes.size + 16 ≤ call.outputExtent := room.trans call.capacity
  exact ⟨regionSlice_valid _ _ _ call.outputAccess.valid fit, regionSlice_inside _ _ _ call.outputAccess.valid fit⟩

theorem output_count {base : Addr} (call : Invocation base) {s : CPU} (work : WorkRegisters call.cpu s) :
    s.reg 22#5 = BitVec.ofNat 64 call.plaintext.bytes.size := by
  rw [work.count, ← input_count call, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem tag_address {base : Addr} (call : Invocation base) {s : CPU} (work : WorkRegisters call.cpu s)
    (payload : s.reg 23#5 = (ciphertextPayload call).base) : s.reg 23#5 + s.reg 22#5 = (tagRegion call).base := by
  simp only [payload, output_count call work, ciphertextPayload, tagRegion, regionSlice, BitVec.ofNat_add, BitVec.add_assoc]

theorem tag_operand_grants {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (sp : s.reg 2#5 = wrapperStack call.cpu) : DataGrants tagOperands s := by
  let workspace := regionSlice (callStack call.cpu) 672 816
  have region := stack_slot call 672 816 (by decide)
  have baseEq : workspace.base = wrapperStack call.cpu := (workspace_address call.cpu).symm
  have aligned : workspace.base.toNat % 8 = 0 := by
    rw [baseEq]
    have := workspace_aligned call
    omega
  have grant (off : Nat) (fit : off + 8 ≤ 816) (align : off % 8 = 0) :
      (Access.read (s.reg 2#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [sp, ← baseEq]
    exact region_access_read s workspace region.1 (fun p hit => path.keeps_read p (call.stackAccess.bytes p (region.2 p hit)))
      off .double fit aligned align
  simp only [tagOperands, DataGrants]
  simpa (config := {decide := true}) only [scalar, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, if_false, List.drop_succ_cons, List.drop_zero,
    List.all_cons, List.all_nil, Bool.and_true, true_and] using
    ⟨grant 768 (by decide) (by decide), grant 776 (by decide) (by decide), grant 720 (by decide) (by decide),
      grant 728 (by decide) (by decide), True.intro⟩

private theorem octet_grant (s : CPU) (src : Reg) (off i : Nat)
    (put : (Access.write (s.reg 7#5 + BitVec.ofNat 64 (off + i)) .byte).permitted s.mem = true) :
    DataGrants (storeLeOctet src off i) s := by
  simp only [storeLeOctet, DataGrants]
  simpa (config := {decide := true}) only [scalar, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, if_false, List.drop_succ_cons, List.drop_zero,
    List.all_cons, List.all_nil, Bool.and_true, true_and] using (And.intro put True.intro)

private theorem tail_grants (s : CPU) (src : Reg) (off : Nat) (indices : List Nat)
    (right : ∀ i ∈ indices, (Access.write (s.reg 7#5 + BitVec.ofNat 64 (off + i)) .byte).permitted s.mem = true) :
    DataGrants (indices.flatMap (storeLeOctet src off)) s := by
  induction indices generalizing s with
  | nil => trivial
  | cons i tail ih =>
    rw [List.flatMap_cons, Crypto.AES128CTR.RISCV64.data_grants_append]
    refine ⟨octet_grant s src off i (right i List.mem_cons_self), ih _ ?_⟩
    intro j item
    let step1 := scalar (.srli 31 src (BitVec.ofNat 6 (8 * i))) 4
    let step2 := scalar (.store .byte 31 7 (BitVec.ofNat 64 (off + i))) 4
    have keep : (step2.step (step1.step s)).reg 7#5 = s.reg 7#5 := by
      change (((s.advance 4).put 31#5 _).advance 4).reg 7#5 = _
      simp (config := {decide := true}) only [Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, if_false]
    change (Access.write ((step2.step (step1.step s)).reg 7#5 + BitVec.ofNat 64 (off + j)) .byte).permitted
      (step2.step (step1.step s)).mem = true
    rw [keep]
    exact step2.permitted_after _ _ (step1.permitted_after _ _ (right j (List.mem_cons_of_mem _ item)))

theorem tag_store_grants {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (target : s.reg 7#5 = (tagRegion call).base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (src : Reg) (off : Nat) (fit : off + 8 ≤ 16) : DataGrants (storeLeWord src off) s := by
  have geom := tag_geometry call room
  have writes (i : Nat) (hi : i < 8) : (Access.write (s.reg 7#5 + BitVec.ofNat 64 (off + i)) .byte).permitted s.mem = true := by
    rw [target]
    exact region_access_write _ _ geom.1 (fun p h => path.keeps_write p (call.outputAccess.writes p (geom.2 p h)))
      (off + i) .byte (by change off + i + 1 ≤ 16; omega) (Nat.mod_one _) (Nat.mod_one _)
  let start := scalar (.store .byte src 7 (BitVec.ofNat 64 off)) 4
  change DataGrants (start :: _) s
  refine ⟨?_, tail_grants (start.step s) src off _ ?_⟩
  · change ((Access.write (s.reg 7#5 + BitVec.ofNat 64 off) .byte).permitted s.mem && true) = true
    simpa only [Bool.and_true, Nat.add_zero] using writes 0 (by decide)
  · intro i member
    have hi := List.mem_range'.mp member
    change (Access.write (s.reg 7#5 + BitVec.ofNat 64 (off + i)) .byte).permitted (start.step s).mem = true
    exact start.permitted_after s _ (writes i (by omega))

theorem output_header_grants {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (work : WorkRegisters call.cpu s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) : DataGrants writeHeader s := by
  have extent := room.trans call.capacity
  have write (off : Nat) (fits : off + 8 ≤ 24) (align : off % 8 = 0) :
      (Access.write (s.reg 21#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [work.output]
    exact region_access_write _ _ call.outputAccess.valid (fun p h => path.keeps_write p (call.outputAccess.writes p h))
      off .double (by change off + 8 ≤ call.outputExtent; unfold gcmRequired at extent; omega) call.outputAligned align
  simp only [writeHeader, DataGrants]
  simp (config := {decide := true}) [scalar, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  refine ⟨write 8 (by decide) (by decide), ?_⟩
  have stable (mem : Arm64.Memory) (dest value addr : Addr) :
      (Access.write addr .double).permitted (mem.write64 dest value) = (Access.write addr .double).permitted mem := by
    simp [Access.permitted]
  rw [stable]
  exact write 16 (by decide) (by decide)

end Crypto.AES128GCMAE.RISCV64
