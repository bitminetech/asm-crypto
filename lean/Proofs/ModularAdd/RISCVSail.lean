import Proofs.ModularAdd.RISCVReplay
import Models.RISCV64SailDecodeAES
import Proofs.AES128CTR.RISCV64SailLinked
import Proofs.RISCV64.SailBorrowPlacement

namespace Crypto.P256.ModAdd.RISCV64.Linked

open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk validAES)
open Crypto.ARM64.Imported (address_reconstruct read8_of_cell allPerm_true_iff)
open Crypto.Keccak256 (byteLength DecodedBytes)
open LeanRV64D LeanRV64D.Functions

private theorem operands_retire {m : Machine} {s : CPU} {ast : instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (valid : validAES op = true) (mem : OperandMemory s (op.accesses s))
    (p : aesInstruction (op.width,ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  generalize width : op.width = bytes at p ⊢
  unfold aesInstruction at p
  simp only at p
  split at p
  next imm b d =>
    obtain rfl := Option.some.inj p
    cases b with | Regidx b =>
      cases d with | Regidx d =>
        subst bytes
        let a := s.reg b + imm.signExtend 64
        have occurs : Access.read a .word ∈ (Op.loadUnsignedWord d b (imm.signExtend 64)).accesses s := by
          simp [Op.accesses,a]
        obtain ⟨place,alignment⟩ := mem.data occurs rfl
        have read := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp mem.permitted _ occurs)).2
        have next := board.of_system (SystemRegistersAgree.setNextPC m (s.advance 4).pc)
        exact aes_lwu_retires m s view d b imm next.bare (next.data (w := .word) alignment)
          (next.physical place alignment (.inl rfl)) (next.ordinary place).1 read
  next r d =>
    obtain rfl := Option.some.inj p
    cases r; cases d; subst bytes
    exact aes_seqz_retires m s view _ _
  next imm r d =>
    obtain rfl := Option.some.inj p
    cases r; cases d; subst bytes
    exact aes_xori_retires m s view _ _ _
  next imm r =>
    obtain rfl := Option.some.inj p
    cases r; subst bytes
    exact aes_bgez_retires m s view _ _ _ board.misa (by decide) (evenAddress_add even (beq_iff_eq.mp valid))
  next =>
    cases eq : polyInstruction (bytes,ast) with
    | none => simp [eq] at p
    | some inner =>
      have same : Op.core inner = op := by simpa [eq] using p
      subst op
      subst bytes
      exact polyOperand_retire board view even valid mem eq

private def checkChunk (c : Array UInt8) : Bool :=
  (c.size == (if ((c[1]!.toBitVec).append c[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2)) &&
    (decodeChunk c).any validAES

structure CheckedSailImage (bytes : List (Array UInt8)) : Prop where
  chunks : bytes.all checkChunk = true
  decode : ∀ machine, DecodeProfile machine → ∀ n < bytes.length,
    ChunkImageDecodeAt aesInstruction decodeChunk bytes machine n

theorem CheckedSailImage.packed {bytes : List (Array UInt8)} (verified : CheckedSailImage bytes)
    (chunk : Array UInt8) (inside : chunk ∈ bytes) : ChunkPacked chunk :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified.chunks chunk inside)).1

private theorem CheckedSailImage.admissible {bytes : List (Array UInt8)} (verified : CheckedSailImage bytes)
    {c : Array UInt8} {op : Op} (member : c ∈ bytes) (dec : decodeChunk c = some op) :
    validAES op = true := by
  have valid := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified.chunks c member)).2
  simpa [dec] using valid

private theorem fetch_member (op : Op) (s : CPU) : Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | core op => exact Crypto.Poly1305.RISCV64.sail_head_fetch op s
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => simp [Op.accesses, Op.width]

abbrev SailRun {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule aesInstruction Op.width Op.step Op.accesses env

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem Scheduled.to_sail {bytes : List (Array UInt8)} {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s out : CPU} {events : List (List Access)} (run : Scheduled bytes base env tick s events out)
    (verified : CheckedSailImage bytes)
    (image : ScheduledCode env bytes base s)
    (scopeRam : ∀ p, scope.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailRun env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction run generalizing m with
  | nil => exact ⟨m, .nil _ _ _, view, fun _ _ => rfl⟩
  | @step tick s out op tail fetched grants later ih =>
    let live := s.write (env.advance tick s)
    let resumed := resumeRAM m live.mem
    have related : StateAgrees resumed live := resumeRAM_registers m s _ view.regs
    have platform : ScalarBoard resumed := board.replaceRAM _
    have protectedCode (j : Nat) (hj : j < byteLength bytes) :=
      env.preserves tick s _ (image.held j hj)
    have liveCode : Loaded bytes base live.mem := by
      intro j hj
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (protectedCode j hj).symm)).trans (image.image j hj)
    have nowExec := image.executable tick s image.place.executable
    have placed : ChunkCodePlacement bytes base live.mem := ⟨image.place.window, nowExec, image.place.packed⟩
    let off := (live.pc - base).toNat
    have pc : live.pc = base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    have parsed := fetch_instruction liveCode fetched
    obtain ⟨site⟩ := decoded_bytes parsed
    have even : live.pc.toNat % 2 = 0 := beq_iff_eq.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grants _ (fetch_member op live))).1
    obtain ⟨packing, fetchPlace⟩ := placed.site_fetch site pc even
    have listed : site.bytes ∈ bytes :=
      (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have index := (DecodedBytes.live_chunk site liveCode).1
    have cert := verified.decode resumed platform.decode _ index
    obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site liveCode pc packing cert
    have operandMemory : OperandMemory live (op.accesses live) :=
      ⟨grants, fun a member hd => data_window_of_scope (rights _ List.mem_cons_self a member) scopeRam hd⟩
    obtain ⟨next, retired, nextView, stable⟩ := operands_retire platform related even (verified.admissible listed site.decoded)
      operandMemory projected
    have head := stepScalar_of_fetch (platform.fetch related.regs.pc related.ram fetchPlace) decoded platform.compressed retired
    have nextCode : ScheduledCode env bytes base (op.step live) := by
      have keep := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions live) (·.x) base (byteLength bytes + 2)
      refine ⟨?_, ⟨placed.window, by simpa only [Arm64.Memory.canExec, keep] using nowExec, placed.packed⟩,
        image.held, image.executable⟩
      intro j hj
      have executable := (allPerm_true_iff _ (·.x) _ _).mp nowExec j (by omega)
      change (live.mem.perm (base + BitVec.ofNat 64 j)).x = true at executable
      have cell := op.protected_cell live (base + BitVec.ofNat 64 j) grants (by simp only [executable, Bool.not_true, Bool.and_false])
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell)).trans (liveCode j hj)
    obtain ⟨final, run, agreement, system⟩ := ih nextCode (fun e h => rights e (List.mem_cons_of_mem _ h))
      (platform.of_system stable) nextView
    have resumedRegisters : SystemRegistersAgree m resumed := fun _ _ => rfl
    exact ⟨final, .cons decoded projected head run, agreement, resumedRegisters.trans (stable.trans system)⟩

end Crypto.P256.ModAdd.RISCV64.Linked
