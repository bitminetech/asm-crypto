import Proofs.BlsFp12Frobenius.RISCVReplay
import Proofs.RISCV64.Generated.SailBlsFp12FrobeniusDecode
import Proofs.ModularAdd.RISCVSail

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (address_reconstruct read8_of_cell allPerm_true_iff)
open Crypto.Keccak256 (byteLength DecodedBytes)
open LeanRV64D LeanRV64D.Functions

def Op.valid : Op → Bool
  | .ordinary op => Crypto.AES128CTR.RISCV64.validAES op
  | .unsignedHalfword .. => true

structure PlacedOperands (s : CPU) (ops : List Observation) : Prop where
  permitted : ops.all (Observation.permitted s.mem) = true
  native : ∀ a, .native a ∈ ops → a.isData = true → RAMWindow a.span.1 a.span.2
  halfword : ∀ addr, .halfwordRead addr ∈ ops → RAMWindow addr 2

private theorem aes_retire {m : Machine} {s : CPU} {ast : instruction} {op : Crypto.AES128CTR.RISCV64.Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (valid : Crypto.AES128CTR.RISCV64.validAES op = true) (mem : OperandMemory s (op.accesses s))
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
        have occurs : Access.read a .word ∈ (Crypto.AES128CTR.RISCV64.Op.loadUnsignedWord d b (imm.signExtend 64)).accesses s := by
          simp [Crypto.AES128CTR.RISCV64.Op.accesses, a]
        obtain ⟨place, alignment⟩ := mem.data occurs rfl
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
      have same : Crypto.AES128CTR.RISCV64.Op.core inner = op := by simpa [eq] using p
      subst op
      subst bytes
      exact polyOperand_retire board view even valid mem eq

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem operands_retire {m : Machine} {s : CPU} {ast : instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (valid : op.valid = true) (mem : PlacedOperands s (op.accesses s))
    (p : frobeniusInstruction (op.width, ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  generalize wd : op.width = bytes at p ⊢
  unfold frobeniusInstruction at p
  simp only at p
  split at p
  next imm b d =>
    by_cases h : bytes = 4
    · rw [h] at p ⊢
      have eq : Op.unsignedHalfword (index d) (index b) imm = op := by simpa using p
      subst op
      cases b with | Regidx b =>
        cases d with | Regidx d =>
          let a := s.reg b + imm.signExtend 64
          have occurs : Observation.halfwordRead a ∈ (Op.unsignedHalfword d b imm).accesses s := by
            simp [Op.accesses, a]
          have place := mem.halfword a occurs
          have allowed := List.all_eq_true.mp mem.permitted _ occurs
          obtain ⟨evenAddr, readable⟩ := Bool.and_eq_true_iff.mp allowed
          have aligned : a.toNat % 2 = 0 := beq_iff_eq.mp evenAddr
          have next := board.of_system (SystemRegistersAgree.setNextPC m (s.advance 4).pc)
          exact lhu_retires m s view d b imm next.bare (board_halfword next a aligned)
            (next.physical place aligned (.inl rfl)) (next.ordinary place).1 readable
    · simp [h] at p
  next =>
    cases projected : aesInstruction (bytes, ast) with
    | none => simp [projected] at p
    | some a =>
      have same : Op.ordinary a = op := by simpa [projected] using p
      subst op
      subst bytes
      have permission : (a.accesses s).all (Access.permitted s.mem) = true :=
        List.all_eq_true.mpr fun event h => List.all_eq_true.mp mem.permitted _ (List.mem_map_of_mem h)
      exact aes_retire board view even valid
        ⟨permission, fun access h kind => mem.native access (List.mem_map_of_mem h) kind⟩ projected

private def checkChunk (c : Array UInt8) : Bool :=
  (c.size == (if ((c[1]!.toBitVec).append c[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2)) &&
    (decodeChunk c).any Op.valid

structure CheckedSailImage (bytes : List (Array UInt8)) : Prop where
  chunks : bytes.all checkChunk = true
  decode : ∀ machine, DecodeProfile machine → ∀ n < bytes.length,
    ChunkImageDecodeAt frobeniusInstruction decodeChunk bytes machine n

theorem verified_wrapper : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile n fit
  apply blsfp12frobeniusDecodeAtStarts machine profile
  have eq := Option.some.inj blsfp12frobeniusDecodeStartsComplete
  rw [← eq]
  exact List.mem_range.mpr fit

theorem CheckedSailImage.packed {bytes : List (Array UInt8)} (verified : CheckedSailImage bytes)
    (chunk : Array UInt8) (inside : chunk ∈ bytes) : ChunkPacked chunk :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified.chunks chunk inside)).1

theorem CheckedSailImage.admissible {bytes : List (Array UInt8)} (verified : CheckedSailImage bytes)
    {c : Array UInt8} {op : Op} (member : c ∈ bytes) (dec : decodeChunk c = some op) :
    op.valid = true := by
  have valid := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified.chunks c member)).2
  simpa [dec] using valid

private theorem fetch_member (op : Op) (s : CPU) : Observation.native (.fetch s.pc op.width) ∈ op.accesses s := by
  cases op with
  | ordinary op =>
    apply List.mem_map_of_mem
    cases op with
    | core op => exact Crypto.Poly1305.RISCV64.sail_head_fetch op s
    | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => simp [Crypto.AES128CTR.RISCV64.Op.accesses, Op.width, Crypto.AES128CTR.RISCV64.Op.width]
  | unsignedHalfword _ _ _ => simp [Op.accesses, Op.width]

inductive SailRun {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Observation) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : SailRun env tick m s [] m s
  | cons {tick : Nat} {m next final : Machine} {s out : CPU} {op : Op} {ast : instruction}
      {events : List (List Observation)}
      (decoded : let cur := s.write (env.advance tick s); let r := resumeRAM m cur.mem
        decodeFetched r (instructionBits cur.mem cur.pc) = some (op.width, .ok ast r))
      (projection : frobeniusInstruction (op.width, ast) = some op)
      (step : stepScalar.run (resumeRAM m (env.advance tick s)) = .ok (some ast) next)
      (tail : SailRun env (tick+1) next (op.step (s.write (env.advance tick s))) events final out) :
      SailRun env tick m s (op.accesses (s.write (env.advance tick s)) :: events) final out

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem Scheduled.to_sail {bytes : List (Array UInt8)} {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s out : CPU} {events : List (List Observation)} (run : Scheduled bytes base env tick s events out)
    (verified : CheckedSailImage bytes)
    (image : ScheduledCode env bytes base s)
    (scopeRam : ∀ p, scope.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope a.event)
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
    obtain ⟨site⟩ := linked_decode_site parsed
    have even : live.pc.toNat % 2 = 0 := beq_iff_eq.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grants _ (fetch_member op live))).1
    obtain ⟨packing, fetchPlace⟩ := placed.site_fetch site pc even
    have listed : site.bytes ∈ bytes :=
      (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have index := (DecodedBytes.live_chunk site liveCode).1
    have cert := verified.decode resumed platform.decode _ index
    obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site liveCode pc packing cert
    have operandMemory : PlacedOperands live (op.accesses live) := by
      refine ⟨grants, ?_, ?_⟩
      · intro access present data
        exact data_window_of_scope (rights _ List.mem_cons_self (.native access) present) scopeRam data
      · intro addr present
        have borrow := rights _ List.mem_cons_self (.halfwordRead addr) present
        have first := scopeRam addr (borrow.1 addr ⟨0, by decide, by simp⟩)
        have last := scopeRam (addr + 1#64) (borrow.1 _ ⟨1, by decide, rfl⟩)
        have lo := first.1
        have hi := first.2
        have ending := last.2
        rw [BitVec.toNat_add] at ending
        change (addr.toNat + 1) % 2^64 + 1 ≤ 0x100000000 at ending
        rw [Nat.mod_eq_of_lt (by omega)] at ending
        exact ⟨lo, by omega⟩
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


end Crypto.BlsFp12Frobenius.RISCV64
