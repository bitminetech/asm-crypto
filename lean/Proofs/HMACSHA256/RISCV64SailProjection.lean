import Models.RISCV64SailDecodeHMAC
import Proofs.RISCV64.SailExtensions
import Proofs.RISCV64.SailInstruction
import Proofs.RISCV64.SailScheduling
import Proofs.HMACSHA256.RISCV64Program

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Transfer the linked HMAC program's extra instructions and pass its shared
SHA instruction subset to the corresponding scalar retirement theorem. -/
theorem hmac_retiresTo_of_projected_width (m : Machine) (s : CPU) (view : StateAgrees m s)
    (bytes : Nat) (ast : instruction) (op : Op) (misaValue : Addr)
    (projection : hmacInstruction (bytes, ast) = some op)
    (width : op.width = bytes)
    (misa : m.regs.get? .misa = some misaValue) (zca : _get_Misa_C misaValue = 1#1)
    (jumpAligned : ∀ d displacement, op = .jal d displacement →
      Sail.BitVec.access (s.pc + displacement) 0 = 0#1)
    (sha : ∀ reference, shaInstruction (bytes, ast) = some reference →
      RetiresTo m bytes ast (reference.step s)) :
    RetiresTo m bytes ast (op.step s) := by
  unfold hmacInstruction at projection
  simp only at projection
  split at projection
  next y x d =>
    injection projection with same
    subst op
    change 4 = bytes at width
    subst bytes
    cases y
    cases x
    cases d
    exact hmac_sub_retires m s view _ _ _
  next imm d =>
    injection projection with same
    subst op
    change 4 = bytes at width
    subst bytes
    cases d
    exact hmac_lui_retires m s view _ imm
  next imm d =>
    injection projection with same
    subst op
    change 4 = bytes at width
    subst bytes
    cases d
    exact hmac_jal_retires m s view _ imm misaValue misa zca (jumpAligned _ _ rfl)
  next =>
    injection projection with same
    subst op
    change 2 = bytes at width
    subst bytes
    exact hmac_c_sub_retires m s view _ _
  next operands =>
    obtain ⟨imm, d⟩ := operands
    cases d
    change some (.scalar ⟨.addi _ 0 (((imm.signExtend 20) ++ 0#12).signExtend 64), bytes⟩) =
      some op at projection
    injection projection with same
    subst op
    exact hmac_c_lui_retires_at_width m s view _ imm bytes
  next =>
    cases decoded : shaInstruction (bytes, ast) with
    | none => simp [decoded] at projection
    | some reference =>
      rw [decoded] at projection
      change some (.scalar reference) = some op at projection
      injection projection with same
      subst op
      exact sha reference decoded

theorem hmac_retiresTo_of_projection (m : Machine) (s : CPU) (view : StateAgrees m s)
    (bytes : Nat) (ast : instruction) (op : Op) (misaValue : Addr)
    (projection : hmacInstruction (bytes, ast) = some op) (width : op.width = bytes)
    (_compressedLuiWidth : ∀ imm d, ast = .C_LUI (imm, d) → bytes = 2)
    (misa : m.regs.get? .misa = some misaValue) (zca : _get_Misa_C misaValue = 1#1)
    (jumpAligned : ∀ d displacement, op = .jal d displacement →
      Sail.BitVec.access (s.pc + displacement) 0 = 0#1)
    (sha : ∀ reference, shaInstruction (bytes, ast) = some reference →
      RetiresTo m bytes ast (reference.step s)) :
    RetiresTo m bytes ast (op.step s) :=
  hmac_retiresTo_of_projected_width m s view bytes ast op misaValue projection width misa zca jumpAligned sha

set_option maxRecDepth 12000 in
theorem hmac_projection_shared (bytes : Nat) (ast : instruction) (op : Op) (reference : Instruction)
    (projected : hmacInstruction (bytes, ast) = some op)
    (noZeroJump : ∀ d imm, op = .jal d imm → d ≠ 0)
    (shared : shaInstruction (bytes, ast) = some reference) :
    op = .scalar reference := by
  unfold hmacInstruction at projected
  simp only at projected
  split at projected
  next y x d => simp [shaInstruction, scalarOp, scalar, expanded] at shared
  next imm d => simp [shaInstruction, scalarOp, scalar, expanded] at shared
  next imm d =>
    injection projected with same
    subst op
    cases d with | Regidx r =>
    have nonzero : r ≠ 0#5 := noZeroJump (index (.Regidx r)) _ rfl
    simp [shaInstruction, scalarOp, scalar, expanded] at shared
    split at shared <;> simp_all
  next operands =>
    obtain ⟨d, r⟩ := operands
    simp [shaInstruction, scalarOp, scalar, expanded, execute_C_SUB] at shared
  next operands =>
    obtain ⟨imm, d⟩ := operands
    simp [shaInstruction, scalarOp, scalar, expanded, execute_C_LUI] at shared
  next =>
    rw [shared] at projected
    change some (.scalar reference) = some op at projected
    exact (Option.some.inj projected).symm

/-- Linked HMAC retirement on a scalar Sail board. The shared instruction
vocabulary uses the SHA operand and data-placement checks directly. -/
theorem hmac_retiresTo_at_placement (m : Machine) (s : CPU) (view : StateAgrees m s)
    (board : ScalarBoard m) (even : s.pc.toNat % 2 = 0)
    (bytes : Nat) (ast : instruction) (op : Op)
    (projection : hmacInstruction (bytes, ast) = some op)
    (width : op.width = bytes)
    (jumpAligned : ∀ d displacement, op = .jal d displacement →
      Sail.BitVec.access (s.pc + displacement) 0 = 0#1)
    (shared : ∀ reference, shaInstruction (bytes, ast) = some reference →
      validOperands reference.op = true ∧
        (∀ a ∈ reference.op.accesses s, DataPlacement a) ∧
        (∀ a ∈ reference.op.accesses s, a.permitted s.mem = true)) :
    RetiresTo m bytes ast (op.step s) := by
  apply hmac_retiresTo_of_projected_width m s view bytes ast op 0x800000000014112d projection width
    board.misa (by decide) jumpAligned
  intro reference known
  obtain ⟨valid, data, permission⟩ := shared reference known
  cases decoded : scalarOp ast with
  | none => simp [shaInstruction, decoded] at known
  | some common =>
    have same : (⟨common, bytes⟩ : Instruction) = reference := Option.some.inj (by
      simpa [shaInstruction, decoded] using known)
    subst reference
    exact projected_retires board view even valid decoded data permission

theorem hmac_retiresTo_of_placement (m : Machine) (s : CPU) (view : StateAgrees m s)
    (board : ScalarBoard m) (even : s.pc.toNat % 2 = 0)
    (bytes : Nat) (ast : instruction) (op : Op)
    (projection : hmacInstruction (bytes, ast) = some op)
    (width : op.width = bytes)
    (_compressedLuiWidth : ∀ imm d, ast = .C_LUI (imm, d) → bytes = 2)
    (jumpAligned : ∀ d displacement, op = .jal d displacement →
      Sail.BitVec.access (s.pc + displacement) 0 = 0#1)
    (shared : ∀ reference, shaInstruction (bytes, ast) = some reference →
      validOperands reference.op = true ∧
        (∀ a ∈ reference.op.accesses s, DataPlacement a) ∧
        (∀ a ∈ reference.op.accesses s, a.permitted s.mem = true)) :
    RetiresTo m bytes ast (op.step s) :=
  hmac_retiresTo_at_placement m s view board even bytes ast op projection width jumpAligned shared

/-- Extract the loaded byte witness from the existing linked fetch, which
checks every byte in the legacy instruction's decoded width. -/
theorem linked_fetch_bytes (r : Routine) (base : Addr) (s : CPU) (op : Op)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op) :
    let off := (s.pc - routineAddress base r).toNat
    decodeAt r off = some op ∧ off + op.width ≤ r.image.size ∧
      ∀ j < op.width, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = r.image[off + j]!.toBitVec := by
  let off := (s.pc - routineAddress base r).toNat
  change decodeAt r off = some op ∧ _
  by_cases inside : off < r.image.size
  · cases instruction : decodeAt r off with
    | none =>
      simp [Routine.fetch, show (s.pc - routineAddress base r).toNat = off from rfl,
        inside, instruction, guard] at fetched
    | some inst =>
      by_cases fits : 0 < inst.width ∧ off + inst.width ≤ r.image.size
      · let loaded := ∀ j < inst.width, s.mem.read8 (s.pc + BitVec.ofNat 64 j) =
            r.image[off + j]!.toBitVec
        have sourceFetch : ((if loaded then some () else none).bind fun _ => some inst) =
            some op := by
          simpa [Routine.fetch, show (s.pc - routineAddress base r).toNat = off from rfl,
            inside, instruction, fits, guard, loaded] using fetched
        by_cases source : loaded
        · rw [if_pos source] at sourceFetch
          have same : inst = op := Option.some.inj sourceFetch
          subst inst
          exact ⟨rfl, fits.2, source⟩
        · simp [source] at sourceFetch
      · simp [Routine.fetch, show (s.pc - routineAddress base r).toNat = off from rfl,
          inside, instruction, fits, guard] at fetched
  · simp [Routine.fetch, show (s.pc - routineAddress base r).toNat = off from rfl,
      inside, guard] at fetched

/-- A local linked body with two executable padding bytes provides every
physical fetch window, including a word read for an aligned compressed
instruction at the end of the body. -/
theorem padded_hmac_fetch_placement (r : Routine) (base : Addr) (s : CPU) (op : Op)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (width : 2 ≤ op.width) (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (ordinary : RAMWindow (routineAddress base r) (r.image.size + 2))
    (executable : s.mem.canExec (routineAddress base r) (r.image.size + 2) = true) :
    FetchPlacement s.mem s.pc := by
  let start := routineAddress base r
  let off := (s.pc - start).toNat
  obtain ⟨_, within, _⟩ := linked_fetch_bytes r base s op fetched
  have endFits : off + 4 ≤ r.image.size + 2 := by
    change off + op.width ≤ r.image.size at within
    omega
  have atPC : start + BitVec.ofNat 64 off = s.pc :=
    Crypto.ARM64.Imported.address_reconstruct start s.pc
  have ram : RAMWindow s.pc 4 := atPC ▸ ordinary.offset (k := off) endFits (by decide)
  have someFetch := List.all_eq_true.mp allowed (.fetch s.pc op.width) (List.mem_cons_self ..)
  have even : s.pc.toNat % 2 = 0 := by
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at someFetch
    exact someFetch.1
  refine ⟨even, ram, ?_⟩
  apply (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) s.pc 4).mpr
  intro j hj
  have grants := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) start
    (r.image.size + 2)).mp executable (off + j) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, atPC] at grants
  exact grants

theorem hmac_decode_from_linked_memory (r : Routine) (base : Addr) (m : Machine) (s : CPU)
    (op : Op) (ast : instruction) (bytes : Nat)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (width : op.width = bytes) (widthMin : 2 ≤ bytes)
    (certificate : decodeResult m (fun idx => r.image[idx]!.toBitVec)
        (s.pc - routineAddress base r).toNat r.image.size = some (bytes, .ok ast m)) :
    decodeFetched m (instructionBits s.mem s.pc) = some (bytes, .ok ast m) := by
  let off := (s.pc - routineAddress base r).toNat
  obtain ⟨_, _, loaded⟩ := linked_fetch_bytes r base s op fetched
  rw [width] at loaded
  have lo (j : Nat) (bound : j < bytes) :
      s.mem.read8 (s.pc + BitVec.ofNat 64 j) = r.image[off + j]!.toBitVec :=
    loaded j bound
  apply decodeFetched_of_image_prefix _ _ certificate
  · simpa only [Arm64.Memory.read16, Nat.add_zero] using
      congrArg₂ BitVec.append (lo 1 (by omega)) (lo 0 (by omega))
  · intro four
    simpa only [Arm64.Memory.read32, littleWord, Nat.add_zero] using
      congrArg₂ BitVec.append
        (congrArg₂ BitVec.append (congrArg₂ BitVec.append (lo 3 (by omega)) (lo 2 (by omega)))
          (lo 1 (by omega)))
        (lo 0 (by omega))

/-- Recover Sail's decoded instruction from the exact bytes fetched by a
linked HMAC step, then certify the actual platform fetch and retirement. -/
theorem hmac_scheduled_step_of_image (r : Routine) (base : Addr) (m : Machine) (s : CPU)
    (op : Op) (ast : instruction) (bytes : Nat)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (width : op.width = bytes) (widthMin : 2 ≤ bytes)
    (certificate : decodeResult m (fun idx => r.image[idx]!.toBitVec)
        (s.pc - routineAddress base r).toNat r.image.size = some (bytes, .ok ast m))
    (bare : BareMachine m) (aligned : Sail.BitVec.access s.pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (grants : FetchGrants s.mem m s.pc)
    (retirement : RetiresTo m bytes ast (op.step s)) :
    ScheduledStep m s (op.step s) ast :=
  ⟨bare, aligned, compressed, grants, bytes,
    hmac_decode_from_linked_memory r base m s op ast bytes fetched width widthMin certificate,
    retirement⟩

theorem hmac_scheduled_step_of_projection (r : Routine) (base : Addr)
    (m : Machine) (s : CPU) (view : StateAgrees m s)
    (op : Op) (ast : instruction) (bytes : Nat) (misaValue : Addr)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (width : op.width = bytes) (widthMin : 2 ≤ bytes)
    (certificate : decodeResult m (fun idx => r.image[idx]!.toBitVec)
        (s.pc - routineAddress base r).toNat r.image.size = some (bytes, .ok ast m))
    (projection : hmacInstruction (bytes, ast) = some op)
    (bare : BareMachine m) (aligned : Sail.BitVec.access s.pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (grants : FetchGrants s.mem m s.pc)
    (compressedLuiWidth : ∀ imm d, ast = .C_LUI (imm, d) → bytes = 2)
    (misa : m.regs.get? .misa = some misaValue) (zca : _get_Misa_C misaValue = 1#1)
    (jumpAligned : ∀ d displacement, op = .jal d displacement →
      Sail.BitVec.access (s.pc + displacement) 0 = 0#1)
    (sha : ∀ reference, shaInstruction (bytes, ast) = some reference →
      RetiresTo m bytes ast (reference.step s)) :
    ScheduledStep m s (op.step s) ast :=
  hmac_scheduled_step_of_image r base m s op ast bytes fetched width widthMin certificate
    bare aligned compressed grants
    (hmac_retiresTo_of_projection m s view bytes ast op misaValue projection width
      compressedLuiWidth misa zca jumpAligned sha)

end Crypto.HMACSHA256.RISCV64
