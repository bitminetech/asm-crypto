import Proofs.Secp256k1PointAffine.X86Arguments
import Proofs.Secp256k1PointAffine.X86Linked

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event read64_write64)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded decodeAt)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.P256.PointLoad.X86_64 (decodeChunk addressArgument)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 17000
set_option maxHeartbeats 6000000

theorem linked_call {base : Val} {s : Cpu} {a : Authority} {off : Nat} {disp : Val}
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (bounded : off + 5 ≤ byteLength image) (fits : off < 2 ^ 64)
    (decoded : decodeAt decodeChunk image off = some ⟨.call (.rel disp), 5⟩)
    (code : loaded image base s) (access : CodeAuthority image base a)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s
      [(s.rip, ⟨.call (.rel disp), 5⟩, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      (step ⟨.call (.rel disp), 5⟩ s) := by
  have rights : PermittedAccesses a s ⟨.call (.rel disp), 5⟩ [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, inside, rfl⟩
      change i < 5 at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact access.code _ (by omega)
    · intro act observed p touched
      obtain rfl := List.mem_singleton.mp observed
      exact slot p touched
  exact LinkedReplay.step (family := family base) (r := Image.parent) live
    (fetch_loaded code pc fits decoded) (.call _) rfl rights (.nil _)

def powerArgumentsRun (s : Cpu) : Cpu := execute powerArguments s

def enteredPower (s : Cpu) : Cpu := step powerJump (powerArgumentsRun s)

def powerEntryEvents (s : Cpu) : List Event :=
  let prep := powerArgumentsRun s
  parentTrace powerArguments s ++ [(prep.rip, powerJump, [⟨true, prep.regs.get .rsp - 8#64, 8⟩])]

structure PowerPrepared (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 17#64
  linkStack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rcx = s.regs.get .rsp
  input : t.regs.get .rdi = s.regs.get .rbp + 64#64
  exponent : t.regs.get .rsi = s.rip + 0x76f#64
  pool : t.regs.get .rdx = s.regs.get .r15
  parentInput : t.regs.get .rbp = s.regs.get .rbp
  parentOutput : t.regs.get .rbx = s.regs.get .rbx
  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14
  parentPool : t.regs.get .r15 = s.regs.get .r15
  mem : t.mem = s.mem
  live : t.ms = none

private theorem rip_step (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rsi {ripRel := true, disp := 0x764#64}, 7⟩ s =
      withArgument s .rsi (s.rip + 7#64 + 0x764#64) 7 := by
  simp [withArgument, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

theorem prepare_power (s : Cpu) (live : s.ms = none) : PowerPrepared s (powerArgumentsRun s) := by
  constructor <;> simp (config := {decide := true}) only [powerArgumentsRun, powerArguments, execute,
    List.foldl_cons, List.foldl_nil, move_state, address_state,
    rip_step, live, withArgument, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  all_goals first | rfl | bv_omega

structure PowerEntry (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = powerBase base
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  link : t.mem.readSize .q (t.regs.get .rsp) = base + 79#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 79#64)
  output : t.regs.get .rcx = s.regs.get .rsp
  input : t.regs.get .rdi = s.regs.get .rbp + 64#64
  exponent : t.regs.get .rsi = base + 0x7a8#64
  pool : t.regs.get .rdx = s.regs.get .r15
  parentInput : t.regs.get .rbp = s.regs.get .rbp
  parentOutput : t.regs.get .rbx = s.regs.get .rbx
  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14
  parentPool : t.regs.get .r15 = s.regs.get .r15
  live : t.ms = none

theorem enter_power {base : Val} {a : Authority} (s : Cpu) (pc : s.rip = base + 57#64)
    (live : s.ms = none) (target : canonical (powerBase base) = true)
    (bytes : loaded image base s) (access : CodeAuthority image base a)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s (powerEntryEvents s) (enteredPower s) ∧ PowerEntry base s (enteredPower s) := by
  let prep := powerArgumentsRun s
  have q : PowerPrepared s prep := prepare_power s live
  have atCall : prep.rip = base + BitVec.ofNat 64 74 := by rw [q.pc, pc, BitVec.add_assoc]; rfl
  have link : prep.rip + 5#64 = base + 79#64 := by rw [atCall, BitVec.add_assoc]; rfl
  have branch : prep.rip + 5#64 + 81#64 = powerBase base := by rw [link, BitVec.add_assoc]; rfl
  have ready : loaded image base prep := by
    intro i hi
    change UInt8.ofBitVec (prep.mem.read _) = _
    rw [q.mem]
    exact bytes i hi
  have grants : Crypto.Poly1305.X86_64.DataGrants a powerArguments s := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  obtain ⟨tr, path⟩ := path_replay frame_checked.2.2.1 pc bytes ⟨access.code, access.separate⟩ grants q.live
  have slot' : ∀ p, DataByte ⟨true, prep.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p := by
    rw [q.linkStack]
    exact slot
  have transfer := linked_call atCall q.live (by decide +kernel) (by decide) frame_checked.2.2.2.1 ready access slot'
  have full := (parent_linked path).append transfer
  rw [parent_trace_exact path] at full
  refine ⟨full, ?_⟩
  have shape : enteredPower s = { prep with
      regs := prep.regs.set .rsp (s.regs.get .rsp - 8#64),
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 79#64), rip := powerBase base } := by
    change step ⟨.call (.rel 81#64), 5⟩ prep = _
    rw [step_call_rel _ q.live (by rwa [branch]), branch, link, q.linkStack, q.mem]
    rfl
  rw [shape]
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, q.live⟩
  · change (prep.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp = _
    exact Regs.get_set_same prep.regs .rsp _
  · change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 79#64)).readSize .q
      ((prep.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp) = _
    rw [Regs.get_set_same]
    exact read64_write64 _ _ _
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rcx)).trans q.output
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans q.input
  · refine (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans ?_
    rw [q.exponent, pc, BitVec.add_assoc]
    rfl
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)).trans q.pool
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbp)).trans q.parentInput
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)).trans q.parentOutput
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r12)).trans q.r12
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r13)).trans q.r13
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r14)).trans q.r14
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r15)).trans q.parentPool

end Crypto.Secp256k1.PointAffine.X86_64
