import Proofs.AES128CTR.X86CtrBatch
import Proofs.AES128CTR.X86EncryptLeaf

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (CTRIncrement)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect callerStack)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (savedReg)

def ctrEncryptEntry (s : Cpu) : Cpu := execute (ctrEncryptArguments ++ [ctrEncryptCall]) s

def ctrEncryptBatch (s : Cpu) : Cpu := executeEncrypt4 (ctrEncryptEntry s)

theorem ctr_encrypt_entry_effect (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x77) (dest : canonical (encryptPC base 0) = true) :
    ctrEncryptEntry s = {s with
      regs := (((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rsp)).set .rsp (s.regs.get .rsp - 8#64))
      rip := encryptPC base 0
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (ctrXorPC base 0x82)} := by
  have code : ctrEncryptEntry s = step ctrEncryptCall (step (move .rsi .rsp) (step (move .rdi .rbx) s)) := rfl
  rw [code, move_effect _ _ _ live, move_effect _ _ _ (by exact live), ctrEncryptCall]
  have span : s.rip + 3#64 + 3#64 + 5#64 = ctrXorPC base 0x82 := by
    rw [pc, ctr_pc_plus, ctr_pc_plus, ctr_pc_plus]
  have target : ctrXorPC base 0x82 + 0x6e#64 = encryptPC base 0 := by
    rw [ctrXorPC, encryptPC, BitVec.add_assoc]
    rfl
  rw [step_call_rel _ (by exact live) (by
    change canonical (s.rip + 3#64 + 3#64 + 5#64 + 0x6e#64) = true
    rwa [span, target])]
  simp (config := {decide := true}) only [span, target, Regs.get_set_ne, BitVec.ofNat_eq_ofNat]

structure CtrEncryptCallAccess (base : Val) (s : Cpu) : Prop where
  target : canonical (encryptPC base 0) = true
  resume : canonical (ctrXorPC base 0x82) = true
  leaf : Encrypt4Access base (ctrEncryptEntry s)
  stackOutsideBatch : ∀ (i j : Fin 8), 8 ≤ (laneAddress (s.regs.get .rsp) i + BitVec.ofNat 64 j.val -
    (s.regs.get .rsp - 8#64)).toNat
  stackOutsideKeys : ∀ (r : Fin 11) (i j : Fin 8), 8 ≤
    (laneAddress (s.regs.get .rbx + BitVec.ofNat 64 (64 * r.val)) i + BitVec.ofNat 64 j.val -
      (s.regs.get .rsp - 8#64)).toNat

structure CtrEncryptResult (base : Val) (s out : Cpu) : Prop where
  ciphertext : encryptReadPlanes out (s.regs.get .rsp) =
    encryptWords (fun i => encryptReadPlanes s (s.regs.get .rbx + BitVec.ofNat 64 (64 * i.val)))
      (encryptReadPlanes s (s.regs.get .rsp))
  stack : out.regs.get .rsp = s.regs.get .rsp
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  bytes : ∀ p, 64 ≤ (p - s.regs.get .rsp).toNat → 424 ≤ (p - (s.regs.get .rsp - 424#64)).toNat →
    out.mem.read p = s.mem.read p
  live : out.ms = none
  pc : out.rip = ctrXorPC base 0x82

attribute [local irreducible] ctrEncryptEntry executeEncrypt4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem ctr_encrypt_batch_effect (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x77) (access : CtrEncryptCallAccess base s) :
    CtrEncryptResult base s (ctrEncryptBatch s) := by
  let entry := ctrEncryptEntry s
  have formula : entry = _ := ctr_encrypt_entry_effect base s live pc access.target
  have running : entry.ms = none := (congrArg Cpu.ms formula).trans live
  have dest : entry.rip = encryptPC base 0 := congrArg Cpu.rip formula
  have stack : entry.regs.get .rsp = s.regs.get .rsp - 8#64 := by rw [formula, Regs.get_set_same]
  have schedule : entry.regs.get .rdi = s.regs.get .rbx := by
    rw [formula]
    simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  have data : encrypt4Buffer entry = s.regs.get .rsp := by
    unfold encrypt4Buffer
    rw [formula]
    simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  have written : entry.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (ctrXorPC base 0x82) := congrArg Cpu.mem formula
  have back : entry.mem.readSize .q (entry.regs.get .rsp) = ctrXorPC base 0x82 := by
    rw [stack, written, readSize_writeSize_q]
  obtain ⟨cipher, sp, cursor, active, preserved, frame⟩ := encrypt4_leaf_effect base entry running dest access.leaf
    (by rw [back]; exact access.resume)
  have agrees (p : Val) (apart : ∀ j : Fin 8, 8 ≤ (p + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 8#64)).toNat) :
      entry.mem.readSize .q p = s.mem.readSize .q p := by
    rw [written]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    exact store64_outside _ _ _ _ (apart ⟨j, hj⟩)
  change CtrEncryptResult base s (executeEncrypt4 entry)
  refine ⟨?_, ?_, ?_, ?_, active, cursor.trans back⟩
  · have inputs : encryptReadPlanes entry (s.regs.get .rsp) = encryptReadPlanes s (s.regs.get .rsp) := by
      funext i
      exact agrees _ (access.stackOutsideBatch i)
    have keys : encrypt4Keys entry = fun i => encryptReadPlanes s (s.regs.get .rbx + BitVec.ofNat 64 (64 * i.val)) := by
      funext r i
      unfold encrypt4Keys
      rw [schedule]
      exact agrees _ (access.stackOutsideKeys r i)
    rw [data, keys, inputs] at cipher
    exact cipher
  · rw [sp, stack, BitVec.sub_add_cancel]
  · intro i
    refine (preserved i).trans ?_
    rw [formula]
    fin_cases i <;> simp (config := {decide := true}) [savedReg, Regs.get_set_ne]
  · intro p away outside
    have work : encrypt4WorkTop entry - 360#64 = s.regs.get .rsp - 424#64 := by
      rw [encrypt4WorkTop, callerStack, stack]
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have callSite : s.regs.get .rsp - 8#64 = (s.regs.get .rsp - 424#64) + BitVec.ofNat 64 416 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have callAway : 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat := by
      rw [callSite]
      exact Crypto.ARM64.Imported.region_store_delta _ _ _ _ _ (by decide) outside
    have leafAway : 416 ≤ (p - (encrypt4WorkTop entry - 360#64)).toNat := by
      rw [work]
      exact Nat.le_trans (by decide) outside
    rw [← data] at away
    exact (frame p away leafAway).trans (by rw [written]; exact store64_outside _ _ _ _ callAway)

end Crypto.AES128CTR.X86_64
