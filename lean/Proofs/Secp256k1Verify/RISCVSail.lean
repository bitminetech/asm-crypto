import Proofs.Secp256k1ECDH.RISCVSail
import Proofs.Secp256k1Verify.RISCVCallCode
import Proofs.RISCV64.Generated.SailSecp256k1VerifyDecode

namespace Crypto.Secp256k1.Verify.RISCV64

open Crypto.X25519.Invert.RISCV64 (Op callerInstruction instruction shift_retires)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Images Loaded Scheduled fetch_head)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength DecodedBytes)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)

set_option maxRecDepth 42000

open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

private def valid : Op → Bool
  | .core (.core op) => validPoly op
  | .core (.branchNonnegative _ d) => d.toNat % 2 == 0
  | .core (.xorImmediate ..) => true
  | .core (.setIfZero ..) => true
  | .core _ => false
  | .shiftRight .. => true

private theorem core_retires {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Crypto.AES128CTR.RISCV64.Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : valid (.core op) = true) (mem : OperandMemory s (op.accesses s))
    (projected : aesInstruction (op.width, ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  generalize w : op.width = bytes at projected ⊢
  unfold aesInstruction at projected
  simp only at projected
  split at projected
  next => obtain rfl := Option.some.inj projected; contradiction
  next x d =>
    obtain rfl := Option.some.inj projected
    cases x; cases d; subst bytes
    exact aes_seqz_retires m s view _ _
  next imm x d =>
    obtain rfl := Option.some.inj projected
    cases x; cases d; subst bytes
    exact aes_xori_retires m s view _ _ _
  next imm r =>
    obtain rfl := Option.some.inj projected
    cases r
    subst bytes
    exact aes_bgez_retires m s view _ _ _ board.misa (by decide)
      (evenAddress_add even (beq_iff_eq.mp legal))
  next =>
    cases eq : polyInstruction (bytes, ast) with
    | none => simp [eq] at projected
    | some byOperand =>
      have same : Crypto.AES128CTR.RISCV64.Op.core byOperand = op := by simpa [eq] using projected
      subst op
      subst bytes
      exact polyOperand_retire board view even legal mem eq

private theorem caller_operands_retire {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : valid op = true) (mem : OperandMemory s (op.accesses s))
    (projected : callerInstruction (op.width, ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  generalize w : op.width = bytes at projected ⊢
  unfold callerInstruction at projected
  simp only at projected
  split at projected
  next count src dst =>
    obtain rfl := Option.some.inj projected
    cases count; cases src; cases dst
    subst bytes
    exact shift_retires m s view _ _ _
  next =>
    cases h : aesInstruction (bytes, ast) with
    | none => simp [h] at projected
    | some inner =>
      have same : Op.core inner = op := by simpa [h] using projected
      subst op
      subst bytes
      exact core_retires board view even legal mem h

private theorem operands_retire {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : valid op = true) (mem : OperandMemory s (op.accesses s))
    (projected : instruction (op.width, ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  unfold instruction at projected
  split at projected
  next inner h =>
    have same : Op.core (.core inner) = op := Option.some.inj projected
    subst op
    exact polyOperand_retire board view even legal mem h
  next => exact caller_operands_retire board view even legal mem projected

set_option maxHeartbeats 16000000 in
private theorem valid_site {base : Addr} {r : Unit} {bytes : Array UInt8} {op : Op}
    (member : bytes ∈ (program base).bytes r)
    (parsed : (program base).decoder r bytes = some op) : valid op = true := by
  have all : (((program base).bytes r).all fun chunk => ((program base).decoder r chunk).any valid) = true := by
    change (((program 0).bytes r).all fun chunk => ((program 0).decoder r chunk).any valid) = true
    cases r; decide +kernel
  simpa only [parsed, Option.any] using (List.all_eq_true.mp all bytes member)

private theorem aes_on_poly (w : Nat) (ast : LeanRV64D.instruction)
    (op : Crypto.Poly1305.RISCV64.Op) (decoded : polyInstruction (w, ast) = some op) :
    aesInstruction (w, ast) = some (.core op) := by
  unfold aesInstruction
  split
  all_goals first
    | (rw [decoded]; rfl)
    | (rename_i shape
       change ast = _ at shape
       subst ast
       change (none : Option Crypto.Poly1305.RISCV64.Op) = some op at decoded
       cases decoded)

private theorem expanded_projection (w : Nat) (ast : LeanRV64D.instruction) (op : Op)
    (projected : callerInstruction (w, ast) = some op) :
    Crypto.X25519.Invert.RISCV64.instruction (w, ast) = some op := by
  unfold Crypto.X25519.Invert.RISCV64.instruction
  cases h : polyInstruction (w, ast) with
  | none => simpa only [h] using projected
  | some inner =>
    unfold callerInstruction at projected
    split at projected
    · rename_i shape
      change ast = _ at shape
      subst ast
      change (none : Option Crypto.Poly1305.RISCV64.Op) = some inner at h
      cases h
    · rw [aes_on_poly w ast inner h] at projected
      exact projected

private theorem caller_certificate {bytes : List (Array UInt8)} {decode : Array UInt8 → Option Op}
    {m : RegisterMachine} {i : Nat} (cert : ChunkImageDecodeAt callerInstruction decode bytes m i) :
    ChunkImageDecodeAt instruction decode bytes m i := by
  obtain ⟨w, ast, op, decoded, projected, parsed⟩ := cert
  exact ⟨w, ast, op, decoded, expanded_projection w ast op projected, parsed⟩

private theorem linked_decode (m : RegisterMachine) (base : Addr) (r : Unit) (i : Nat)
    (profile : DecodeProfile m) (inside : i < ((program base).bytes r).length) :
    ChunkImageDecodeAt instruction ((program base).decoder r) ((program base).bytes r) m i := by
  cases r with
  | unit =>
    have here : i ∈ checkedSecp256k1VerifyStarts := by
      rw [← Option.some.inj secp256k1verifyDecodeStartsComplete, List.mem_range]
      exact inside
    exact caller_certificate (secp256k1verifyDecodeAtStarts m profile i here)

abbrev SailRun {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule instruction Op.width Op.step Op.accesses env

theorem scheduled_transfer_preserves_system {base : Addr} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : Scheduled (program base) env tick s events out) (code : Loaded (program base) s.mem)
    (place : ∀ r : Unit, ChunkCodePlacement ((program base).bytes r) ((program base).address r) s.mem)
    (held : ∀ (r : Unit) (j : Nat), j < byteLength ((program base).bytes r) + 2 →
      scope.protected ((program base).address r + BitVec.ofNat 64 j))
    (data : ∀ p, scope.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailRun env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil => exact ⟨m, .nil .., view, fun _ _ => rfl⟩
  | @step tick s out r op tail fetched grants later ih =>
    let c := s.write (env.advance tick s)
    let resumed := resumeRAM m c.mem
    have rb : ScalarBoard resumed := board.replaceRAM _
    have rv : StateAgrees resumed c := resumeRAM_registers m s _ view.regs
    have cells (rt : Unit) (j : Nat) (hj : j < byteLength ((program base).bytes rt) + 2) :=
      env.preserves tick s _ (held rt j hj)
    have code' : Loaded (program base) c.mem := by
      refine ⟨?_, ?_⟩
      · intro rt j hj
        exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells rt j (by omega)).symm)).trans
          (code.bytes rt j hj)
      · intro rt j hj
        have same := cells rt j (by omega)
        change s.mem.cells _ = c.mem.cells _ at same
        simpa only [Arm64.Memory.perm, ← same] using code.readOnly rt j hj
    have placed (rt : Unit) : ChunkCodePlacement ((program base).bytes rt) ((program base).address rt) c.mem :=
      ⟨(place rt).window, (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells rt)).symm.trans
        (place rt).executable, (place rt).packed⟩
    let off := (c.pc - (program base).address r).toNat
    have position : c.pc = (program base).address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
    have same := Option.some.inj ((Images.fetch_loaded code' position
      (c.pc - (program base).address r).isLt parsed).symm.trans fetched)
    subst expected
    obtain ⟨site⟩ := (program base).decoded_bytes parsed
    have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have legal := valid_site member site.decoded
    have fetch : Access.fetch c.pc op.width ∈ op.accesses c := by
      rw [fetch_head]
      exact List.mem_cons_self
    have even : c.pc.toNat % 2 = 0 := beq_iff_eq.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grants _ fetch)).1
    obtain ⟨packed, fetchPlace⟩ := (placed r).site_fetch site position even
    have certHere := linked_decode resumed base r _ rb.decode (DecodedBytes.live_chunk site (code'.bytes r)).1
    obtain ⟨ast, dec, proj⟩ := certified_packed_chunk_fetched site (code'.bytes r) position packed certHere
    have memory : OperandMemory c (op.accesses c) := by
      refine ⟨grants, ?_⟩
      intro a h kind
      have inside := within_scope (rights _ List.mem_cons_self _ h)
      cases a with
      | fetch => cases kind
      | read | write => exact RAMWindow.of_bytes (fun j hj => data _ (inside j hj))
    obtain ⟨next, retired, nextView, stable⟩ := operands_retire rb rv even legal memory proj
    have step := stepScalar_of_fetch (rb.fetch rv.regs.pc rv.ram fetchPlace) dec rb.compressed retired
    have nextPlace (rt : Unit) :
        ChunkCodePlacement ((program base).bytes rt) ((program base).address rt) (op.step c).mem := by
      refine ⟨(place rt).window, ?_, (place rt).packed⟩
      apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
      intro j hj
      rw [op.permissions]
      exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (placed rt).executable j hj
    obtain ⟨final, run, agree, system⟩ := ih (code'.after_step grants) nextPlace
      (fun e h => rights e (List.mem_cons_of_mem _ h)) (rb.of_system stable) nextView
    have resumedRegisters : SystemRegistersAgree m resumed := fun _ _ => rfl
    exact ⟨final, .cons dec proj step run, agree, resumedRegisters.trans (stable.trans system)⟩

end Crypto.Secp256k1.Verify.RISCV64
