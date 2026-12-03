import Proofs.RISCV64.SailBorrowPlacement
import Proofs.RISCV64.SailOperandProof
import Proofs.Poly1305.RISCV64SailReplay
import Proofs.Poly1305.RISCV64Linked
import Proofs.RISCV64.SailOpSchedule

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (fetchBytes)
open Crypto.ARM64.Imported (address_reconstruct)
open LeanRV64D

/-- Layout and operands at the live head of each step of a linked call. -/
inductive LinkedScheduleFacts {routines : List CallRoutine} {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} :
    {tick : Nat} → {s : CPU} → {events : List (List Access)} → {out : CPU} →
    LinkedSchedule routines base env tick s events out → Prop where
  | nil (tick : Nat) (s : CPU) : LinkedScheduleFacts (.nil tick s)
  | step {tick : Nat} {s out : CPU} {r : CallRoutine} {op : Op}
      {events : List (List Access)} {member : r ∈ routines}
      {fetched : fetch (routineInstructions r) (routineAddress base r)
        (s.write (env.advance tick s)) = some op}
      {granted : (op.accesses (s.write (env.advance tick s))).all
        (Access.permitted (env.advance tick s)) = true}
      {rest : LinkedSchedule routines base env (tick + 1)
        (op.step (s.write (env.advance tick s))) events out}
      (image : loaded (routineInstructions r) (routineAddress base r) (s.write (env.advance tick s)))
      (place : ChunkCodePlacement (routineInstructions r) (routineAddress base r) (env.advance tick s))
      (operands : ∀ a ∈ op.accesses (s.write (env.advance tick s)),
        a.isData = true → RAMWindow a.span.1 a.span.2)
      (later : LinkedScheduleFacts rest) :
      LinkedScheduleFacts (.step member fetched granted rest)

theorem LinkedSchedule.to_sail {routines : List CallRoutine} {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {events : List (List Access)}
    (path : LinkedSchedule routines base env tick s events out)
    (facts : LinkedScheduleFacts path)
    (valid : ∀ r ∈ routines, ((routineInstructions r).all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (certificate : ∀ (m : Machine) r, r ∈ routines → ∀ n, DecodeProfile m →
      n < (routineInstructions r).length →
      ChunkImageDecodeAt polyInstruction decodeChunk (routineInstructions r) m n)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual := by
  induction facts generalizing m with
  | nil tick s => exact ⟨m, .nil tick m s, view, fun _ _ => rfl⟩
  | @step tick s out r op events member fetched granted rest image place operands later ih =>
    let bytes := routineInstructions r
    let address := routineAddress base r
    let live := s.write (env.advance tick s)
    let resumed := resumeRAM m (env.advance tick s)
    have related : StateAgrees resumed live := resumeRAM_registers m s (env.advance tick s) view.regs
    have sys : SystemRegistersAgree m resumed := fun _ _ => rfl
    have platform := board.of_system sys
    let off := (live.pc - address).toNat
    have pc : live.pc = address + BitVec.ofNat 64 off := (address_reconstruct address live.pc).symm
    have bound : off < 2^64 := (live.pc - address).isLt
    have parsed : decodeAt bytes off = some op := by
      cases h : decodeAt bytes off with
      | none =>
        change (decodeAt bytes off).bind (fun expected =>
          decodeChunk (fetchBytes (fun a => UInt8.ofBitVec (live.mem.read8 a))
            live.pc expected.width)) = some op at fetched
        rw [h] at fetched
        cases fetched
      | some prior =>
        have old := fetch_loaded image pc bound h
        change fetch bytes address live = some op at fetched
        rw [fetched] at old
        rw [← Option.some.inj old]
    obtain ⟨site⟩ := sail_parsed_site parsed
    have grant := List.all_eq_true.mp granted _ (sail_head_fetch op live)
    have even : live.pc.toNat % 2 = 0 := by
      change (Access.fetch live.pc op.width).permitted live.mem = true at grant
      simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at grant
      exact grant.1
    obtain ⟨packed, fetchPlace⟩ := place.site_fetch site pc even
    obtain ⟨ast, decoded, projected⟩ :=
      certified_packed_chunk_fetched site image pc packed (certificate resumed r member site.before.length
        platform.decode (DecodedBytes.live_chunk site image).1)
    have listed : site.bytes ∈ (routineInstructions r) := by
      exact (congrArg (fun xs => site.bytes ∈ xs) site.partition).mpr (by simp)
    have legal : validPoly op = true := by
      simpa [site.decoded] using List.all_eq_true.mp (valid r member) site.bytes listed
    have checked := polyOperand_retire platform related even legal ⟨granted, operands⟩ projected
    obtain ⟨after, retired, next, stable⟩ := checked
    have head := stepScalar_of_fetch
      (platform.fetch related.regs.pc related.ram fetchPlace) decoded platform.compressed retired
    obtain ⟨actual, run, final, system⟩ :=
      ih (platform.of_system stable) next
    exact ⟨actual, .cons decoded projected head run, final, sys.trans (stable.trans system)⟩

theorem LinkedSchedule.placement {routines : List CallRoutine} {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {events : List (List Access)}
    (path : LinkedSchedule routines base env tick s events out)
    (image : ∀ r ∈ routines, loaded (routineInstructions r) (routineAddress base r) s)
    (place : ∀ r ∈ routines,
      ChunkCodePlacement (routineInstructions r) (routineAddress base r) s.mem)
    (held : ∀ r ∈ routines, ∀ j < Crypto.Keccak256.byteLength (routineInstructions r),
      P (routineAddress base r + BitVec.ofNat 64 j))
    (exec : ∀ tick cpu r, r ∈ routines →
      cpu.mem.canExec (routineAddress base r) (Crypto.Keccak256.byteLength (routineInstructions r) + 2) = true →
      (env.advance tick cpu).canExec (routineAddress base r)
        (Crypto.Keccak256.byteLength (routineInstructions r) + 2) = true)
    (data : ∀ e ∈ events, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2) :
    LinkedScheduleFacts path := by
  induction path with
  | nil tick s => exact .nil tick s
  | @step tick s out r op events member fetched granted rest ih =>
    let live := s.write (env.advance tick s)
    have liveImage (r : CallRoutine) (listed : r ∈ routines) :
        loaded (routineInstructions r) (routineAddress base r) live := by
      intro j hj
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
        (env.preserves tick s _ (held r listed j hj)).symm)).trans (image r listed j hj)
    have livePlace (r : CallRoutine) (listed : r ∈ routines) :
        ChunkCodePlacement (routineInstructions r) (routineAddress base r) live.mem :=
      ⟨(place r listed).window, exec tick s r listed (place r listed).executable, (place r listed).packed⟩
    have nextPlace (r : CallRoutine) (listed : r ∈ routines) :
        ChunkCodePlacement (routineInstructions r) (routineAddress base r) (op.step live).mem := by
      have keep := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions live)
        (·.x) (routineAddress base r) (Crypto.Keccak256.byteLength (routineInstructions r) + 2)
      exact ⟨(place r listed).window, by simpa only [Arm64.Memory.canExec, keep] using (livePlace r listed).executable,
        (place r listed).packed⟩
    have nextImage (r : CallRoutine) (listed : r ∈ routines) :
        loaded (routineInstructions r) (routineAddress base r) (op.step live) := by
      intro j hj
      have executable := (Crypto.ARM64.Imported.allPerm_true_iff live.mem (·.x) _ _).mp
        (livePlace r listed).executable j (by omega)
      have cell := op.protected_cell live (routineAddress base r + BitVec.ofNat 64 j) granted (by simp [executable])
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ cell)).trans (liveImage r listed j hj)
    exact .step (member := member) (fetched := fetched) (granted := granted) (liveImage r member) (livePlace r member) (data _ List.mem_cons_self)
      (ih nextImage nextPlace (fun e h => data e (List.mem_cons_of_mem _ h)))

end Crypto.Poly1305.RISCV64
