import Proofs.Poly1305.RISCV64SailReplay
import Proofs.AES128CTR.RISCV64SailSites
import Proofs.RISCV64.SailOpSchedule
import Proofs.AES128CTR.RISCV64Schedule
import Models.RISCV64SailWindow
import Models.RISCV64SailDecodeAES
import Proofs.AES128CTR.RISCV64Linked

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength DecodedBytes decodeSequence instructionAt)
open LeanRV64D LeanRV64D.Functions

private theorem fetch_mem (op : Op) (s : CPU) : Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | core inner => exact Crypto.Poly1305.RISCV64.sail_head_fetch inner s
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => simp [Op.accesses, Op.width]

private theorem decoded_site {r : CtrRoutine} {off : Nat} {op : Op}
    (parsed : r.decode off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width r.bytes 0 off op) := by
  unfold CtrRoutine.decode instructionAt at parsed
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact Crypto.Keccak256.decodedBytes scanned present

set_option maxRecDepth 65536

private theorem aesOperands_retire {m : Machine} {s : CPU} {ast : instruction} {op : Op}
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

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.HMACSHA256.RISCV64 (within_scope)

structure CtrBoard (base : Addr) (s : CPU) (scope : BorrowScope) where
  machine : Machine
  board : ScalarBoard machine
  state : StateAgrees machine s
  image : ∀ r : CtrRoutine, RAMWindow (r.address base) (byteLength r.bytes + 2)
  fetch : ∀ r : CtrRoutine, s.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  ram : ∀ p, scope.protected p → RAMWindow p 1

abbrev CtrSailRun {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule aesInstruction Op.width Op.step Op.accesses env

abbrev CtrCerts := ∀ (m : Machine) (r : CtrRoutine) i, DecodeProfile m → i < r.bytes.length →
  ChunkImageDecodeAt aesInstruction decodeChunk r.bytes m i

theorem scheduled_transfer_preserves_system {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : CtrScheduledRun base env tick s events out) (code : CtrCodeLoaded base s.mem)
    (place : ∀ r : CtrRoutine, ChunkCodePlacement r.bytes (r.address base) s.mem)
    (held : ∀ p, codeBytes base p → scope.protected p)
    (data : ∀ p, scope.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    (cert : CtrCerts) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, CtrSailRun env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil => exact ⟨m, .nil .., view, fun _ _ => rfl⟩
  | @step tick s out r op tail fetched grants later ih =>
    let c := s.write (env.advance tick s)
    let resumed := resumeRAM m c.mem
    have rb : ScalarBoard resumed := board.replaceRAM _
    have rv : StateAgrees resumed c := resumeRAM_registers m s _ view.regs
    have cells (rt : CtrRoutine) (j : Nat) (hj : j < byteLength rt.bytes + 2) :=
      env.preserves tick s _ (held _ ⟨rt,j,hj,rfl⟩)
    have code' : CtrCodeLoaded base c.mem := by
      refine ⟨?_,?_⟩
      · intro rt j hj
        exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells rt j (by omega)).symm)).trans
          (code.bytes rt j hj)
      · intro rt j hj
        have same := cells rt j (by omega)
        change s.mem.cells _ = c.mem.cells _ at same
        simpa only [Arm64.Memory.perm, ← same] using code.readOnly rt j hj
    have placed (rt : CtrRoutine) : ChunkCodePlacement rt.bytes (rt.address base) c.mem :=
      ⟨(place rt).window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells rt)).symm.trans
        (place rt).executable,(place rt).packed⟩
    let off := (c.pc - r.address base).toNat
    have position : c.pc = r.address base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    obtain ⟨expected,parsed,_⟩ := Option.bind_eq_some_iff.mp fetched
    have same := Option.some.inj ((r.fetch_loaded code' position (c.pc-r.address base).isLt parsed).symm.trans fetched)
    subst expected
    obtain ⟨site⟩ := decoded_site parsed
    have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have valid := ctr_site_valid member site.decoded
    have even : c.pc.toNat % 2 = 0 := beq_iff_eq.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grants _ (fetch_mem op c))).1
    obtain ⟨packed,fetchPlace⟩ := (placed r).site_fetch site position even
    have certHere := cert resumed r _ rb.decode (DecodedBytes.live_chunk site (code'.bytes r)).1
    obtain ⟨ast,dec,proj⟩ := certified_packed_chunk_fetched site (code'.bytes r) position packed certHere
    have memory : OperandMemory c (op.accesses c) := by
      refine ⟨grants,?_⟩
      intro a h kind
      have inside := within_scope (rights _ List.mem_cons_self _ h)
      cases a with
      | fetch => cases kind
      | read | write => exact RAMWindow.of_bytes (fun j hj => data _ (inside j hj))
    obtain ⟨next,retired,nextView,stable⟩ := aesOperands_retire rb rv even valid memory proj
    have step := stepScalar_of_fetch (rb.fetch rv.regs.pc rv.ram fetchPlace) dec rb.compressed retired
    have nextPlace (rt : CtrRoutine) : ChunkCodePlacement rt.bytes (rt.address base) (op.step c).mem := by
      refine ⟨(place rt).window,?_,(place rt).packed⟩
      apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
      intro j hj
      rw [op.permissions]
      exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (placed rt).executable j hj
    obtain ⟨final,run,agree,system⟩ := ih (code'.after_step grants) nextPlace
      (fun e h => rights e (List.mem_cons_of_mem _ h)) (rb.of_system stable) nextView
    have resumedRegisters : SystemRegistersAgree m resumed := fun _ _ => rfl
    exact ⟨final, .cons dec proj step run, agree, resumedRegisters.trans (stable.trans system)⟩

theorem scheduled_transfer {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : CtrScheduledRun base env tick s events out) (code : CtrCodeLoaded base s.mem)
    (place : ∀ r : CtrRoutine, ChunkCodePlacement r.bytes (r.address base) s.mem)
    (held : ∀ p, codeBytes base p → scope.protected p)
    (data : ∀ p, scope.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    (cert : CtrCerts) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, CtrSailRun env tick m s events final out ∧ StateAgrees final out := by
  obtain ⟨final, run, agreement, _⟩ := scheduled_transfer_preserves_system path code place held data rights cert board view
  exact ⟨final, run, agreement⟩

end Crypto.AES128CTR.RISCV64
