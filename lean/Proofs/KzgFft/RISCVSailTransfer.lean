import Proofs.KzgFft.RISCVSailImages
import Proofs.RISCV64.SailOpSchedule
import Proofs.RISCV64.SailChunkFetch
import Proofs.Poly1305.RISCV64SailReplay

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op operands_retire)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength DecodedBytes)
open Crypto.HMACSHA256.RISCV64 (within_scope)

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def codeBytes (entry : CPU) (p : Addr) : Prop :=
  ∃ (r : Piece) (j : Nat), j < byteLength ((images entry.pc).bytes r) + 2 ∧
    p = (images entry.pc).address r + BitVec.ofNat 64 j

/-- The field addition and subtraction use the wider integer projection.
The fetched linked image determines which projection applies to the decoded Sail AST. -/
inductive SailRun (base : Addr) {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : SailRun base env tick m s [] m s
  | cons {tick : Nat} {m next final : Machine} {s out : CPU} {op : Op} {ast : LeanRV64D.instruction}
      {events : List (List Access)} {r : Piece}
      (fetch : (images base).fetch r (s.write (env.advance tick s)) = some op)
      (decoded : let cur := s.write (env.advance tick s); let resumed := resumeRAM m cur.mem
        decodeFetched resumed (instructionBits cur.mem cur.pc) = some (op.width, .ok ast resumed))
      (projection : project r (op.width,ast) = some op)
      (step : stepScalar.run (resumeRAM m (env.advance tick s)) = .ok (some ast) next)
      (tail : SailRun base env (tick+1) next (op.step (s.write (env.advance tick s))) events final out) :
      SailRun base env tick m s (op.accesses (s.write (env.advance tick s)) :: events) final out

private theorem retire {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Op} {r : Piece}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : admissible r op = true) (mem : OperandMemory s (op.accesses s))
    (p : project r (op.width,ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  cases r with
  | main | reversal | mul => exact operands_retire board view even legal mem p
  | add | sub =>
    cases op with
    | shiftLeft => contradiction
    | core inner =>
      obtain ⟨op,proj,same⟩ := Option.map_eq_some_iff.mp p
      cases same
      exact Crypto.BlsG2Mul.Standard.RISCV64.combined_operands_retire board view even legal mem proj

private theorem fetch_access (op : Op) (s : CPU) : Access.fetch s.pc op.width ∈ op.accesses s := by
  have h := Linked.fetch_head op s
  rw [h]
  exact List.mem_cons_self

theorem scheduled_transfer_preserves_system (entry : CPU) {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : Linked.Scheduled (images entry.pc) env tick s events out) (code : Linked.Loaded (images entry.pc) s.mem)
    (place : ∀ r : Piece, ChunkCodePlacement ((images entry.pc).bytes r) ((images entry.pc).address r) s.mem)
    (held : ∀ p, codeBytes entry p → scope.protected p)
    (data : ∀ p, scope.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailRun entry.pc env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil => exact ⟨m, .nil .., view, fun _ _ => rfl⟩
  | @step tick s out r op tail fetched grants later ih =>
    let c : CPU := s.write (env.advance tick s)
    let resumed := resumeRAM m c.mem
    have rb : ScalarBoard resumed := board.replaceRAM _
    have rv : StateAgrees resumed c := resumeRAM_registers m s _ view.regs
    have cells (rt : Piece) (j : Nat) (hj : j < byteLength ((images entry.pc).bytes rt) + 2) :=
      env.preserves tick s _ (held _ ⟨rt,j,hj,rfl⟩)
    have code' : Linked.Loaded (images entry.pc) c.mem := by
      refine ⟨?_,?_⟩
      · intro rt j hj
        exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells rt j (by omega)).symm)).trans
          (code.bytes rt j hj)
      · intro rt j hj
        have same := cells rt j (by omega)
        change s.mem.cells _ = c.mem.cells _ at same
        simpa only [Arm64.Memory.perm, ← same] using code.readOnly rt j hj
    have placed (rt : Piece) : ChunkCodePlacement ((images entry.pc).bytes rt) ((images entry.pc).address rt) c.mem :=
      ⟨(place rt).window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells rt)).symm.trans
        (place rt).executable,(place rt).packed⟩
    let off := (c.pc - (images entry.pc).address r).toNat
    have position : c.pc = (images entry.pc).address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    obtain ⟨expected,parsed,_⟩ := Option.bind_eq_some_iff.mp fetched
    have same := Option.some.inj (((images entry.pc).fetch_loaded code' position (c.pc-(images entry.pc).address r).isLt parsed).symm.trans fetched)
    subst expected
    obtain ⟨site⟩ := (images entry.pc).decoded_bytes parsed
    have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have legal := image_admissible entry r member site.decoded
    have even : c.pc.toNat % 2 = 0 := beq_iff_eq.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grants _ (fetch_access op c))).1
    obtain ⟨packed,fetchPlace⟩ := (placed r).site_fetch site position even
    have certHere := image_decode entry resumed r rb.decode _ (DecodedBytes.live_chunk site (code'.bytes r)).1
    obtain ⟨ast,dec,proj⟩ := certified_packed_chunk_fetched site (code'.bytes r) position packed certHere
    have memory : OperandMemory c (op.accesses c) := by
      refine ⟨grants,?_⟩
      intro a h kind
      have inside := within_scope (rights _ List.mem_cons_self _ h)
      cases a with
      | fetch => cases kind
      | read | write => exact RAMWindow.of_bytes (fun j hj => data _ (inside j hj))
    obtain ⟨next,retired,nextView,stable⟩ := retire (r := r) rb rv even legal memory proj
    have step := stepScalar_of_fetch (rb.fetch rv.regs.pc rv.ram fetchPlace) dec rb.compressed retired
    have nextPlace (rt : Piece) : ChunkCodePlacement ((images entry.pc).bytes rt) ((images entry.pc).address rt) (op.step c).mem := by
      refine ⟨(place rt).window,?_,(place rt).packed⟩
      apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
      intro j hj
      rw [op.permissions]
      exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (placed rt).executable j hj
    obtain ⟨final,run,agree,system⟩ := ih (code'.after_step grants) nextPlace
      (fun e h => rights e (List.mem_cons_of_mem _ h)) (rb.of_system stable) nextView
    have resumedRegisters : SystemRegistersAgree m resumed := fun _ _ => rfl
    exact ⟨final, .cons fetched dec proj step run, agree, resumedRegisters.trans (stable.trans system)⟩

#print axioms scheduled_transfer_preserves_system
end Crypto.Kzg.Fft.RISCV64
