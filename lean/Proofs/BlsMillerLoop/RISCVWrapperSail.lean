import Models.RISCV64SailWindow
import Proofs.BlsMillerLoop.RISCVWrapper
import Proofs.RISCV64.SailOpSchedule
import Proofs.RISCV64.SailChunkRun

set_option autoImplicit false

set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.BlsMillerLoop.Image
open Crypto.BlsFp12CyclotomicPow.RISCV64 (Op sailInstruction operands_retire fetch_access)

open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength DecodedBytes)
open Crypto.HMACSHA256.RISCV64 (within_scope)

set_option maxRecDepth 65536

private theorem valid_site  {bytes : Array UInt8} {op : Op}
    (member : bytes ∈ riscvInstructions) (parsed : decodeChunk bytes = some op) : op.valid = true := by
  have all : (riscvInstructions.all fun chunk => (decodeChunk chunk).any Op.valid) = true := by decide +kernel
  simpa [parsed] using List.all_eq_true.mp all bytes member

abbrev SailRun {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule sailInstruction Op.width Op.step Op.accesses env

theorem scheduled_transfer_preserves_system {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : LinkedSchedule base env tick s events out) (code : LinkedCodeLoaded base s.mem)
    (place : ChunkCodePlacement riscvInstructions base s.mem)
    (held : ∀ j < byteLength riscvInstructions + 2, scope.protected (base + BitVec.ofNat 64 j))
    (data : ∀ p, scope.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailRun env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil => exact ⟨m, .nil .., view, fun _ _ => rfl⟩
  | @step tick s out op tail fetched grants later ih =>
    let c := s.write (env.advance tick s)
    let resumed := resumeRAM m c.mem
    have rb : ScalarBoard resumed := board.replaceRAM _
    have rv : StateAgrees resumed c := resumeRAM_registers m s _ view.regs
    have cells (j : Nat) (hj : j < byteLength riscvInstructions + 2) :=
      env.preserves tick s _ (held j hj)
    have code' : LinkedCodeLoaded base c.mem := by
      refine ⟨?_,?_⟩
      · intro j hj
        exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells j (by omega)).symm)).trans
          (code.bytes j hj)
      · intro j hj
        have same := cells j (by omega)
        change s.mem.cells _ = c.mem.cells _ at same
        simpa only [Arm64.Memory.perm, ← same] using code.readOnly j hj
    have placed : ChunkCodePlacement riscvInstructions base c.mem :=
      ⟨place.window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells)).symm.trans
        place.executable,place.packed⟩
    let off := (c.pc - base).toNat
    have position : c.pc = base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    obtain ⟨expected,parsed,_⟩ := Option.bind_eq_some_iff.mp fetched
    have same := Option.some.inj ((fetch_loaded code' position (c.pc-base).isLt parsed).symm.trans fetched)
    subst expected
    obtain ⟨site⟩ := decoded_bytes parsed
    have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have legal := valid_site member site.decoded
    have even : c.pc.toNat % 2 = 0 := beq_iff_eq.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grants _ (fetch_access op c))).1
    obtain ⟨packed,fetchPlace⟩ := placed.site_fetch site position even
    have certHere := decoded_official resumed rb.decode _ (DecodedBytes.live_chunk site code'.bytes).1
    obtain ⟨ast,dec,proj⟩ := certified_packed_chunk_fetched site code'.bytes position packed certHere
    have memory : OperandMemory c (op.accesses c) := by
      refine ⟨grants,?_⟩
      intro a h kind
      have inside := within_scope (rights _ List.mem_cons_self _ h)
      cases a with
      | fetch => cases kind
      | read | write => exact RAMWindow.of_bytes (fun j hj => data _ (inside j hj))
    obtain ⟨next,retired,nextView,stable⟩ := operands_retire rb rv even legal memory proj
    have step := stepScalar_of_fetch (rb.fetch rv.regs.pc rv.ram fetchPlace) dec rb.compressed retired
    have nextPlace : ChunkCodePlacement riscvInstructions base (op.step c).mem := by
      refine ⟨place.window,?_,place.packed⟩
      apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
      intro j hj
      rw [op.permissions]
      exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp placed.executable j hj
    obtain ⟨final,run,agree,system⟩ := ih (code'.after_step grants) nextPlace
      (fun e h => rights e (List.mem_cons_of_mem _ h)) (rb.of_system stable) nextView
    have resumedRegisters : SystemRegistersAgree m resumed := fun _ _ => rfl
    exact ⟨final, .cons dec proj step run, agree, resumedRegisters.trans (stable.trans system)⟩

#print axioms scheduled_transfer_preserves_system

end Crypto.BlsMillerLoop.RISCV64
