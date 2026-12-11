import Models.RISCV64SailDecodeKeccak
import Proofs.RISCV64.SailChunkRun
import Proofs.Keccak256.RISCV64Scheduling

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open LeanRV64D (instruction)

set_option maxRecDepth 65536

private def validOp : Op → Bool
  | .core (.scalar i) => validOperands i.op
  | _ => true

private def validChunk (c : Array UInt8) : Bool :=
  (c.size == (if ((c[1]!.toBitVec).append c[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2)) &&
    (decodeChunk c).any validOp

set_option maxHeartbeats 40000000 in
private theorem validImage : instructions.all validChunk = true := by decide +kernel

theorem keccak_chunks_packed (c : Array UInt8) (member : c ∈ instructions) : ChunkPacked c :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp validImage c member)).1

private theorem site_valid {c : Array UInt8} {op : Op} (member : c ∈ instructions)
    (decoded : decodeChunk c = some op) : ChunkPacked c ∧ validOp op = true := by
  have h := List.all_eq_true.mp validImage c member
  simpa [validChunk, ChunkPacked, decoded] using h

private theorem operandRetires {m : Machine} {s : CPU} {op : Op} {ast : instruction}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (projected : keccakInstruction (op.width,ast) = some op) (valid : validOp op = true)
    (placement : ∀ a ∈ op.observations s, a.isData = true → DataPlacement a)
    (allowed : (op.observations s).all (allowed s) = true) : RetiresTo m op.width ast (op.step s) := by
  generalize width : op.width = n at projected ⊢
  unfold keccakInstruction at projected
  split at projected
  case h_1 imm r d =>
    obtain rfl := Option.some.inj projected
    cases r; cases d; subst n
    exact keccak_xori_retires m s view _ _ _
  case h_2 r l d =>
    obtain rfl := Option.some.inj projected
    cases r; cases l; cases d; subst n
    exact hmac_sub_retires m s view _ _ _
  case h_3 =>
    cases eq : scalarOp ast with
    | none => simp [shaInstruction, eq] at projected
    | some o =>
      have same : Op.core (.scalar ⟨o,n⟩) = op := by simpa [shaInstruction, eq] using projected
      subst op
      apply projected_retires board view even valid eq
      · intro a h
        apply placement a (List.mem_cons_of_mem _ h)
        cases a with
        | read | write => rfl
        | fetch => cases o <;> simp [Crypto.RISCV64.Op.accesses] at h
      · exact fun a h => List.all_eq_true.mp allowed a (List.mem_cons_of_mem _ h)

private theorem siteOfDecoded {off : Nat} {op : Op} (d : decodeAt off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width instructions 0 off op) := by
  unfold decodeAt instructionAt at d
  obtain ⟨sites,sequence,picked⟩ := Option.bind_eq_some_iff.mp d
  obtain ⟨entry,found,r⟩ := Option.bind_eq_some_iff.mp picked
  have isOff : entry.1 = off := by simpa using List.find?_some found
  have v : entry.2 = op := Option.some.inj r
  have eq : entry = (off,op) := Prod.ext isOff v
  exact decodedBytes sequence (eq ▸ List.mem_of_find?_eq_some found)

/-- Each scheduled transition checks the actual Sail decode, retires the same
AST, and records its projected architectural fetch and data accesses. -/
inductive SailSchedule (base : Addr) {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List Access → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : SailSchedule base env tick m s [] m s
  | cons {tick : Nat} {m next final : Machine} {s out : CPU} {op : Op} {ast : instruction}
      {events : List Access}
      (decoded : let cur := s.write (env.advance tick s); let r := resumeRAM m cur.mem
        decodeFetched r (instructionBits cur.mem cur.pc) = some (op.width, .ok ast r))
      (projection : keccakInstruction (op.width,ast) = some op)
      (step : stepScalar.run (resumeRAM m (env.advance tick s)) = .ok (some ast) next)
      (tail : SailSchedule base env (tick+1) next (op.step (s.write (env.advance tick s))) events final out) :
      SailSchedule base env tick m s (op.observations (s.write (env.advance tick s)) ++ events) final out

private theorem headFetch (op : Op) (s : CPU) : Access.fetch s.pc op.width ∈ op.observations s := by
  cases op with
  | core i => cases i <;> exact List.mem_cons_self
  | xorImmediate => exact List.mem_cons_self

theorem schedule_sail {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {code : List Op} {events : List Access}
    (path : ScheduledExecution base env tick s code events out)
    (cert : ∀ m, DecodeProfile m → ∀ n, n < instructions.length →
      ChunkImageDecodeAt keccakInstruction decodeChunk instructions m n)
    (image : loaded base s) (protect : ImageReadOnly base s)
    (place : ChunkCodePlacement instructions base s.mem)
    (held : ∀ j < byteLength instructions + 2, P (base + BitVec.ofNat 64 j))
    (data : ∀ a ∈ events, a.isData = true → RAMWindow a.span.1 a.span.2)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailSchedule base env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil => exact ⟨m, .nil .., view, fun _ _ => rfl⟩
  | @step tick s out op code tail step grant later ih =>
    let c := s.write (env.advance tick s)
    let r := resumeRAM m c.mem
    have rv : StateAgrees r c := resumeRAM_registers m s _ view.regs
    have rb : ScalarBoard r := board.replaceRAM _
    have cells (j : Nat) (hj : j < byteLength instructions + 2) :=
      env.preserves tick s _ (held j hj)
    have image' : loaded base c := fun j hj =>
      (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells j (by omega)).symm)).trans (image j hj)
    have ro : ImageReadOnly base c := by
      intro j hj
      change (((env.advance tick s).perm _).w && !((env.advance tick s).perm _).x) = false
      have h := cells j (by omega)
      change (s.mem.cells _) = (env.advance tick s).cells _ at h
      simpa only [Arm64.Memory.perm, ← h] using protect j hj
    have executable : c.mem.canExec base (byteLength instructions + 2) = true :=
      (Crypto.ARM64.Imported.canExec_cells_eq s.mem _ base _ cells).symm.trans place.executable
    have place' : ChunkCodePlacement instructions base c.mem := ⟨place.window,executable,place.packed⟩
    let off := (c.pc-base).toNat
    have atPC : c.pc = base + BitVec.ofNat 64 off := (Crypto.ARM64.Imported.address_reconstruct _ _).symm
    obtain ⟨expected,im,_⟩ := Option.bind_eq_some_iff.mp step
    have live := fetch_loaded image' atPC (c.pc-base).isLt im
    have eq := Option.some.inj (live.symm.trans step)
    subst expected
    obtain ⟨site⟩ := siteOfDecoded im
    have member : site.bytes ∈ instructions := (congrArg (site.bytes ∈ ·) site.partition).mpr
      (List.mem_append_right _ List.mem_cons_self)
    have values := site_valid member site.decoded
    have even : c.pc.toNat % 2 = 0 := beq_iff_eq.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grant _ (headFetch op c))).1
    have fetchPlace := (place'.site_fetch site atPC even).2
    have certHere := cert r rb.decode _ (DecodedBytes.live_chunk site image').1
    obtain ⟨ast,dec,proj⟩ := certified_packed_chunk_fetched site image' atPC values.1 certHere
    have dataHere (a : Access) (h : a ∈ op.observations c) (kind : a.isData = true) : DataPlacement a := by
      have window := data a (List.mem_append_left _ h) kind
      have permitted := List.all_eq_true.mp grant a h
      cases a with
      | fetch => cases kind
      | read | write => exact ⟨window, beq_iff_eq.mp (Bool.and_eq_true_iff.mp permitted).1⟩
    obtain ⟨next,retired,nview,sys⟩ := operandRetires rb rv even proj values.2 dataHere grant
    have actual := stepScalar_of_fetch (rb.fetch rv.regs.pc rv.ram fetchPlace) dec rb.compressed retired
    have nextImage : loaded base (op.step c) := fun j hj =>
      (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (op.protect c _ grant (ro j hj)))).trans (image' j hj)
    have nextRO : ImageReadOnly base (op.step c) := by
      intro j h
      simp only [op.mem_perm]
      exact ro j h
    have nextPlace : ChunkCodePlacement instructions base (op.step c).mem := by
      refine ⟨place.window,?_,place.packed⟩
      apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
      intro j hj
      rw [op.mem_perm]
      exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp executable j hj
    obtain ⟨final,run,agree,system⟩ := ih nextImage nextRO nextPlace
      (fun a h => data a (List.mem_append_right _ h)) (rb.of_system sys) nview
    exact ⟨final, .cons dec proj actual run, agree, sys.trans system⟩

end Crypto.Keccak256.RISCV64
