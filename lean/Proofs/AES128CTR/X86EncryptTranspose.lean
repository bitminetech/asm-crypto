import Proofs.AES128CTR.X86EncryptRound
import Proofs.AES128CTR.X86BitsliceLeaf

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect immediate immediate_effect)

def encryptForwardEntry (s : Cpu) : Cpu := step forwardBitsliceCall (execute forwardBitsliceArgs s)
def encryptInverseEntry (s : Cpu) : Cpu := step inverseBitsliceCall (execute inverseBitsliceArgs s)

def encryptBitslicePC (base : Val) : Val := base + BitVec.ofNat 64 bitsliceOffset

theorem encrypt_forward_call_effect (base : Val) (s : Cpu) (pc : s.rip = encryptPC base 0xe) (live : s.ms = none)
    (target : canonical (encryptBitslicePC base) = true) :
    let out := encryptForwardEntry s
    EncryptCallEffect s out (encryptPC base 0x23) (encryptBitslicePC base) ∧
      out.regs.get .rbx = s.regs.get .rdi ∧ out.regs.get .rbp = s.regs.get .rsi ∧
      out.regs.get .rdi = s.regs.get .rsi ∧ out.regs.get .rsi = bitsliceDirectionAddress base false := by
  let args := execute forwardBitsliceArgs s
  obtain ⟨schedule, buffer, data, mode, regs, memory, running, cursor⟩ := forward_bitslice_arguments s live
  have callPC : args.rip = encryptPC base 0x1e := by
    rw [cursor, pc, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  have ret : args.rip + 5#64 = encryptPC base 0x23 := by
    rw [callPC, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  have dest : args.rip + 5#64 + 0x6d#64 = encryptBitslicePC base := by
    rw [callPC]
    unfold encryptPC encryptBitslicePC
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (base + ·) encrypt_call_targets.1
  obtain ⟨entry, stack, mem, active, keep⟩ := aes_direct_call_effect args 0x6d#64 running (by rwa [dest])
  have saved := regs .rsp (by decide) (by decide) (by decide) (by decide)
  have placed : s.rip + 16#64 + 0x11e2#64 = bitsliceDirectionAddress base false := by
    rw [pc]
    simp only [encryptPC, bitsliceDirectionAddress, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  dsimp only [encryptForwardEntry, forwardBitsliceCall]
  refine ⟨⟨entry.trans dest, ?_, ?_, active⟩, (keep _ (by decide)).trans schedule,
    (keep _ (by decide)).trans buffer, (keep _ (by decide)).trans data, (keep _ (by decide)).trans (mode.trans placed)⟩
  · rw [stack, saved]
    rfl
  · rw [mem, ret, saved, memory]
    rfl

theorem inverse_bitslice_arguments (s : Cpu) (live : s.ms = none) :
    let out := execute inverseBitsliceArgs s
    out.regs.get .rdi = s.regs.get .rbp ∧ out.regs.get .rsi = s.rip + 10#64 + 0x1197#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 10#64 := by
  simp only [inverseBitsliceArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdi .rbp live, bitslice_direction_argument_effect _ _ (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]

theorem encrypt_inverse_call_effect (base : Val) (s : Cpu) (pc : s.rip = encryptPC base 0x67) (live : s.ms = none)
    (target : canonical (encryptBitslicePC base) = true) :
    let out := encryptInverseEntry s
    EncryptCallEffect s out (encryptPC base 0x76) (encryptBitslicePC base) ∧
      out.regs.get .rdi = s.regs.get .rbp ∧ out.regs.get .rsi = bitsliceDirectionAddress base true := by
  let args := execute inverseBitsliceArgs s
  obtain ⟨data, mode, rsp, mem, active, cursor⟩ := inverse_bitslice_arguments s live
  have callPC : args.rip = encryptPC base 0x71 := by
    rw [cursor, pc, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  have ret : args.rip + 5#64 = encryptPC base 0x76 := by
    rw [callPC, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  have dest : args.rip + 5#64 + 0x1a#64 = encryptBitslicePC base := by
    rw [callPC]
    unfold encryptPC encryptBitslicePC
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (base + ·) encrypt_call_targets.2.2.2
  obtain ⟨atLeaf, stack, memory, running, reg⟩ := aes_direct_call_effect args 0x1a#64 active (by rwa [dest])
  have placed : s.rip + 10#64 + 0x1197#64 = bitsliceDirectionAddress base true := by
    rw [pc]
    simp only [encryptPC, bitsliceDirectionAddress, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  dsimp only [encryptInverseEntry, inverseBitsliceCall]
  refine ⟨⟨atLeaf.trans dest, ?_, ?_, running⟩, (reg _ (by decide)).trans data, (reg _ (by decide)).trans (mode.trans placed)⟩
  · rw [stack, rsp]
    rfl
  · rw [memory, ret, rsp, mem]
    rfl

structure EncryptBitsliceAccess (base : Val) (s : Cpu) (inverse : Bool) : Prop where
  branches : BitsliceBranches base
  literals : BitsliceLiterals base s.mem
  workspace : BitsliceLeafSeparation s
  directionPointer : s.regs.get .rsi = bitsliceDirectionAddress base inverse
  direction : s.mem.readSize .q (s.regs.get .rsi) = if inverse then 1#64 else 0#64

structure EncryptTransposeFootprint (s : Cpu) (buffer p : Val) : Prop where
  buffer : 64 ≤ (p - buffer).toNat
  stack : 40 ≤ (p - (s.regs.get .rsp - 40#64)).toNat

set_option maxRecDepth 8192 in
theorem encrypt_bitslice_call (base : Val) (s ready : Cpu) (buffer link : Val) (inverse : Bool)
    (call : EncryptCallEffect s ready link (encryptBitslicePC base)) (data : ready.regs.get .rdi = buffer)
    (access : EncryptBitsliceAccess base ready inverse) (ret : canonical link = true)
    (apart : ∀ i j : Fin 8, 8 ≤ (laneAddress buffer i + BitVec.ofNat 64 j.val - encryptCallStack s).toNat) :
    let out := executeBitslice ready
    encryptReadPlanes out buffer = (if inverse then unbitslice else bitslice) (encryptReadPlanes s buffer) ∧
    out.rip = link ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none ∧
    (∀ r, r = .rbx ∨ r = .rbp → out.regs.get r = ready.regs.get r) ∧
    (∀ p, EncryptTransposeFootprint s buffer p → out.mem.read p = s.mem.read p) := by
  have target : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by rwa [call.link]
  obtain ⟨mem, pc, stack, _, _, _, _, active, regs, _⟩ :=
    bitslice_leaf_effect ready base call.live call.pc access.branches access.literals access.workspace target
  have source : (fun i : Fin 8 => ready.mem.readSize .q (laneAddress (ready.regs.get .rdi) i)) =
      encryptReadPlanes s buffer := by
    funext i
    rw [data]
    apply Mem.readN_congr _ _ _ 8
    intro j fits
    exact call.outside _ (apart i ⟨j, fits⟩)
  have packed : (executeBitslice ready).mem =
      writeLanes (leafSaveMemory ready) buffer
        ((if inverse then unbitslice else bitslice) (encryptReadPlanes s buffer)) (List.finRange 8) := by
    rw [mem, access.direction, data]
    have input : (fun i : Fin 8 => ready.mem.readSize .q (laneAddress buffer i)) = encryptReadPlanes s buffer := by
      rwa [data] at source
    rw [input]
    cases inverse <;> rfl
  refine ⟨?_, pc.trans call.link, ?_, active, regs, ?_⟩
  · funext i
    unfold encryptReadPlanes
    rw [packed, read_lane_written, if_pos (List.mem_finRange i)]
    rfl
  · rw [stack, call.stack, encryptCallStack, BitVec.sub_add_cancel]
  · intro p outside
    have floor : leafStack ready = s.regs.get .rsp - 40#64 := by
      rw [leafStack, call.stack]
      simp [encryptCallStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have slot : encryptCallStack s = (s.regs.get .rsp - 40#64) + BitVec.ofNat 64 32 := by
      simp [encryptCallStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [packed, lane_stores_outside _ _ _ _ _ outside.buffer]
    exact (leaf_memory_outside ready p (by rw [floor]; exact Nat.le_trans (by decide) outside.stack)).trans
      (call.outside p (by rw [slot]; exact Crypto.ARM64.Imported.region_store_delta _ _ _ _ _ (by decide) outside.stack))

end Crypto.AES128CTR.X86_64
