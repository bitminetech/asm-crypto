import Proofs.ChaCha20.X86BlockGrants

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess address_reconstruct)
open Crypto.X86_64 (DataByte byteView byteView_read Event)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

inductive BlockOp : Op → Prop where
  | load (r a) : BlockOp (.vload .dqu r a)
  | store (a r) : BlockOp (.vstore .dqu a r)
  | registerToVector (size x r) : BlockOp (.vmovg true size x r)
  | loadWord (size x a) : BlockOp (.vmovgld size x a)
  | vectorMove (size d s) : BlockOp (.vmov size d s)
  | vectorAdd (d s) : BlockOp (.vbin .addd d s)
  | vectorXor (d s) : BlockOp (.vbin .xor d s)
  | vectorOr (d s) : BlockOp (.vbin .or d s)
  | laneShift (kind width r n) : BlockOp (.vshifti kind width r n)
  | byteShift (dir r n) : BlockOp (.vshiftdq dir r n)
  | shuffle (width d s n) : BlockOp (.vshuf width d s n)
  | initialize (n) : BlockOp (.mov .d (.reg .rax) (.imm n))
  | decrement : BlockOp (.un .dec .d (.reg .rax))
  | branch (disp) : BlockOp (.jcc .ne disp)
  | ret : BlockOp .ret

def blockOp : (op : Op) → Option (PLift (BlockOp op))
  | .vload .dqu r a => some ⟨.load r a⟩
  | .vstore .dqu a r => some ⟨.store a r⟩
  | .vmovg true size x r => some ⟨.registerToVector size x r⟩
  | .vmovgld size x a => some ⟨.loadWord size x a⟩
  | .vmov size d s => some ⟨.vectorMove size d s⟩
  | .vbin .addd d s => some ⟨.vectorAdd d s⟩
  | .vbin .xor d s => some ⟨.vectorXor d s⟩
  | .vbin .or d s => some ⟨.vectorOr d s⟩
  | .vshifti kind width r n => some ⟨.laneShift kind width r n⟩
  | .vshiftdq dir r n => some ⟨.byteShift dir r n⟩
  | .vshuf width d s n => some ⟨.shuffle width d s n⟩
  | .mov .d (.reg .rax) (.imm n) => some ⟨.initialize n⟩
  | .un .dec .d (.reg .rax) => some ⟨.decrement⟩
  | .jcc .ne disp => some ⟨.branch disp⟩
  | .ret => some ⟨.ret⟩
  | _ => none

def blockForm (op : Op) : Bool := (blockOp op).isSome

private def returnsLast : List Instr → Bool
  | [] | [_] => true
  | i :: j :: rest => !Crypto.X86_64.isReturn i && returnsLast (j :: rest)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
private theorem form_checked : blockPath.all (fun i => blockForm i.op) = true ∧ returnsLast blockPath = true := by
  decide +kernel

set_option maxRecDepth 16384

set_option maxHeartbeats 5600000 in
/-- The block preserves each address register until its return. -/
theorem address_registers (i : Instr) (s : Cpu) (form : blockForm i.op = true)
    (nonreturn : Crypto.X86_64.isReturn i = false) (live : s.ms = none) (r : GPR) (other : r ≠ .rax) :
    (step i s).regs.get r = s.regs.get r := by
  rcases i with ⟨op, len⟩
  have shape : BlockOp op := ((blockOp op).get form).down
  cases shape
  all_goals try simp [Crypto.X86_64.isReturn] at nonreturn
  all_goals
    simp (config := { decide := true }) [step, Cpu.stopped, live, Cpu.setRip, Cpu.setXmm, Cpu.halt, Cpu.setReg, Cpu.writeMem128,
      Cpu.writeMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setRipChecked,
      VBinKind.isMinMax, vbinFlags, Cpu.withSimd, wellFormed2, Operand.isMem,
      Regs.get_set_ne _ _ _ _ other.symm]
  all_goals repeat' split
  all_goals try rfl

set_option maxHeartbeats 4900000 in
theorem block_memory_outside (i : Instr) (s : Cpu) (form : blockForm i.op = true) (live : s.ms = none)
    (accesses : List DataAccess) (observe : accessed i s = some accesses) (a : Val)
    (stable : ∀ access ∈ accesses, access.write = true → ¬DataByte access a) :
    (step i s).mem.read a = s.mem.read a := by
  rcases i with ⟨op, len⟩
  have shape : BlockOp op := ((blockOp op).get form).down
  cases shape
  all_goals
    simp (config := { decide := true }) [step, Cpu.stopped, live, Cpu.setRip, Cpu.setXmm, Cpu.halt, Cpu.setReg,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setRipChecked, Cpu.popValue,
      VBinKind.isMinMax, vbinFlags, Cpu.withSimd, wellFormed2, Operand.isMem]
  all_goals repeat' split
  all_goals try rfl
  all_goals
    rename_i address reg _
    let dst := address.addr s (s.rip + BitVec.ofNat 64 len)
    have observed : accesses = [⟨true, dst, 16⟩] := by
      injection observe with eq
      exact eq.symm
    have limit : 16 ≤ (a - dst).toNat := by
      by_contra! near
      apply stable ⟨true, dst, 16⟩ (by rw [observed]; simp) rfl
      exact ⟨(a - dst).toNat, near, (address_reconstruct dst a).symm⟩
    rw [← byteView_read, ← byteView_read]
    have cells := storeWords_outside dst (fun j => (s.getXmm reg).extractLsb' (32 * j) 32)
      (byteView s.mem) 4 (by decide) a limit
    have effect := store128_words s dst (s.getXmm reg)
    rw [← effect] at cells
    exact Crypto.ARM64.Imported.read8_of_cell _ cells

inductive BlockReplay (base : Val) (authority : Authority) :
    Cpu → List Instr → List Event → Cpu → Prop where
  | nil (s : Cpu) : BlockReplay base authority s [] [] s
  | step {s out : Cpu} {i : Instr} {tail : List Instr} {events : List Event} {accesses : List DataAccess}
      (live : s.ms = none) (fetched : fetch base s = some i) (form : blockForm i.op = true)
      (observe : accessed i s = some accesses) (permitted : PermittedAccesses authority s i accesses)
      (later : BlockReplay base authority (X86.step i s) tail events out) :
    BlockReplay base authority s (i :: tail) ((s.rip, i, accesses) :: events) out

private theorem block_image_size : Crypto.Keccak256.byteLength blockInstructions = blockSize := by
  decide +kernel

private theorem loaded_after {base : Val} {s : Cpu} {i : Instr} {accesses : List DataAccess} {authority : Authority}
    (code : loaded base s) (form : blockForm i.op = true) (live : s.ms = none)
    (observe : accessed i s = some accesses) (permitted : PermittedAccesses authority s i accesses)
    (limits : BlockAuthority base s authority)
    (exclusive : ∀ p, authority.executable p → ¬authority.writable p) : loaded base (step i s) := by
  intro j within
  have inCode : j < blockSize := by rwa [← block_image_size]
  have executable := (limits.code j inCode).2
  have keep := block_memory_outside i s form live accesses observe (atByte base j) (by
    intro a member write inside
    exact exclusive _ executable (by simpa only [write, if_true] using (permitted.2 a member _ inside).2))
  exact (congrArg UInt8.ofBitVec keep).trans (code j within)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7200000 in
private theorem retire_path {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr}
    (path : AddressPath base s code out) (image : loaded base s) (limits : BlockAuthority base s authority)
    (form : code.all (fun i => blockForm i.op) = true) (endAtReturn : returnsLast code = true)
    (liveOut : out.ms = none) (exclusive : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, BlockReplay base authority s code events out := by
  induction path with
  | nil s => exact ⟨[], .nil s⟩
  | @step s out off i tail pc fits decoded later ih =>
    have completed : (execute tail (step i s)).ms = none := by
      have run {a b : Cpu} {ops : List Instr} (h : AddressPath base a ops b) : execute ops a = b := by
        induction h with
        | nil => rfl
        | step _ _ _ _ step => exact step
      rw [run later]
      exact liveOut
    have continued := Crypto.Keccak256.X86_64.run_live_before tail (step i s) completed
    have live := Crypto.Keccak256.X86_64.step_live_before i s continued
    have chosen : blockForm i.op = true := (Bool.and_eq_true_iff.mp form).1
    obtain ⟨accesses, observe, permitted⟩ := permitted_block_step pc decoded authority limits
    have fetched := fetch_loaded image pc fits decoded
    cases tail with
    | nil =>
      cases later
      exact ⟨_, .step live fetched chosen observe permitted (.nil _)⟩
    | cons k rest =>
      have noReturn : Crypto.X86_64.isReturn i = false := by
        cases check : Crypto.X86_64.isReturn i <;> simp [returnsLast, check] at endAtReturn ⊢
      have kept (r : GPR) (other : r ≠ .rax) :=
        address_registers i s chosen noReturn live r other
      have next : BlockAuthority base (step i s) authority := by
        refine ⟨limits.code, ?_, ?_, ?_, ?_, limits.literal, ?_⟩
        · simpa only [keyAddress, kept .rdi (by decide)] using limits.key
        · simpa only [counterAddress, kept .rsi (by decide)] using limits.counter
        · simpa only [nonceAddress, kept .rdx (by decide)] using limits.nonce
        · simpa only [outputAddress, kept .rcx (by decide)] using limits.output
        · simpa only [kept .rsp (by decide)] using limits.link
      obtain ⟨events, tail⟩ := ih (loaded_after image chosen live observe permitted limits exclusive)
        next (Bool.and_eq_true_iff.mp form).2 (Bool.and_eq_true_iff.mp endAtReturn).2 liveOut
      exact ⟨_, .step live fetched chosen observe permitted tail⟩

theorem block_replay {base : Val} {s : Cpu} (pc : s.rip = base) (entry : BlockEntry s)
    (image : loaded base s) (authority : Authority) (limits : BlockAuthority base s authority)
    (exclusive : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, BlockReplay base authority s blockPath events (runBlock s) := by
  have running := (block_serial s entry).live
  have ms := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp running)
  exact retire_path (block_path s pc entry) image limits form_checked.1 form_checked.2 ms exclusive

end Crypto.ChaCha20.X86_64
