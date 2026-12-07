import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMNormalize
import Proofs.BlsG1Double.SelectMemory

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG1Double (later_read)
open Crypto.ChaCha20.ARM64 (execute)

def normWord (s : State) (i : Nat) :=
  s.mem.read64 (s.readReg64 .x11+BitVec.ofNat 64 (8 * i)) &&& s.readReg64 .x20

structure NormRights (s : State) : Prop where
  input : (copiedRegion (s.readReg64 .x11) 6).Valid
  output : (copiedRegion (s.readReg64 .x12) 6).Valid
  distinct : (copiedRegion (s.readReg64 .x12) 6).Disjoint (copiedRegion (s.readReg64 .x11) 6)
  readable : ∀ i < 6, s.mem.canRead (s.readReg64 .x11+BitVec.ofNat 64 (8 * i)) 8 = true
  writable : ∀ i < 6, s.mem.canWrite (s.readReg64 .x12+BitVec.ofNat 64 (8 * i)) 8 = true

def normMany (s : State) : Nat → State
  | 0 => s
  | n+1 => runDecoded normalizePair (normMany s n)

structure NormRun (s t : State) (n : Nat) : Prop where
  pc : t.pc = s.pc+BitVec.ofNat 64 (16*n)
  stack : t.sp = s.sp
  live : t.status = s.status
  memory : t.mem = writeWords s.mem (s.readReg64 .x12) (normWord s) (2*n)
  src : t.readReg64 .x11 = s.readReg64 .x11+BitVec.ofNat 64 (16*n)
  dst : t.readReg64 .x12 = s.readReg64 .x12+BitVec.ofNat 64 (16*n)
  mask : t.readReg64 .x20 = s.readReg64 .x20
  point : t.readReg64 .x19 = s.readReg64 .x19
  platform : PlatformFrame s t

private theorem frame_offset (p : Address) (n j : Nat) :
    p+BitVec.ofNat 64 (16*n)+BitVec.ofNat 64 (8 * j) = p+BitVec.ofNat 64 (8*(2*n+j)) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  congr 2
  omega

theorem norm_pair_rights {s t : State} {n : Nat} (base : NormRights s)
    (prior : NormRun s t n) (left : n < 3) : NormalizePermits t := by
  have rd (j : Nat) (hj : j < 2) :
      t.mem.canRead (t.readReg64 .x11+BitVec.ofNat 64 (8 * j)) 8 = true := by
    rw [prior.memory,prior.src,frame_offset]
    exact writeWords_canRead _ _ _ _ _ _ (base.readable _ (by omega))
  have wr (j : Nat) (hj : j < 2) :
      t.mem.canWrite (t.readReg64 .x12+BitVec.ofNat 64 (8 * j)) 8 = true := by
    rw [prior.memory,prior.dst,frame_offset,writeWords_canWrite]
    exact base.writable _ (by omega)
  have z : ∀ p : Address, p+BitVec.ofNat 64 (8*0) = p := BitVec.add_zero
  exact ⟨by simpa only [z] using rd 0 (by decide),rd 1 (by decide),
    by simpa only [z] using wr 0 (by decide),wr 1 (by decide)⟩

private theorem norm_reg (s : State) (r : Arm64.Reg) (a : r ≠ .x9) (b : r ≠ .x10)
    (c : r ≠ .x11) (d : r ≠ .x12) :
    (normalizeValues s).readReg64 r = s.readReg64 r := by
  cases r <;> simp_all (config := {decide := true}) [normalizeValues,State.setPC,State.setMem,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,Reg.x9,Reg.x10,Reg.x11,Reg.x12]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem normalize_many (s : State) (rights : NormRights s) (n : Nat) (fits : n ≤ 3) :
    NormRun s (normMany s n) n := by
  induction n with
  | zero => exact ⟨(BitVec.add_zero _).symm,rfl,rfl,rfl,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm,rfl,rfl,Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _⟩
  | succ n ih =>
    let t := normMany s n
    have prior : NormRun s t n := ih (by omega)
    have ops := normalize_pair t (norm_pair_rights rights prior (by omega))
    change NormRun s (runDecoded normalizePair t) (n+1)
    rw [ops]
    refine ⟨?_,prior.stack,prior.live,?_,?_,?_,(norm_reg t _ (by decide) (by decide) (by decide) (by decide)).trans prior.mask,
      (norm_reg t _ (by decide) (by decide) (by decide) (by decide)).trans prior.point,
      prior.platform.trans (ops ▸ Crypto.AES128CTR.ARM64.decoded_register_frame keepX18 normalizePair t (by decide +kernel))⟩
    · change t.pc+16#64 = _
      rw [prior.pc,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · have val (j : Nat) (hj : j < 2) :
          t.mem.read64 (t.readReg64 .x11+BitVec.ofNat 64 (8 * j)) =
            s.mem.read64 (s.readReg64 .x11+BitVec.ofNat 64 (8*(2*n+j))) := by
        rw [prior.memory,prior.src,frame_offset]
        exact later_read s.mem (s.readReg64 .x12) (s.readReg64 .x11) (normWord s) (2*n) (2*n+j) 6
          rights.output rights.input (.inr rights.distinct) (by omega) (by omega)
      have lo := val 0 (by decide)
      have hi := val 1 (by decide)
      simp only [show BitVec.ofNat 64 (8*0) = 0#64 by rfl,BitVec.add_zero,Nat.add_zero] at lo
      change (t.mem.write64 (t.readReg64 .x12) (t.mem.read64 (t.readReg64 .x11) &&& t.readReg64 .x20)).write64
        (t.readReg64 .x12+8#64) (t.mem.read64 (t.readReg64 .x11+8#64) &&& t.readReg64 .x20) = _
      rw [lo,hi,prior.mask,prior.memory,prior.dst,show 2*(n+1) = (2*n+1)+1 by omega,
        writeWords,writeWords]
      have first := frame_offset (s.readReg64 .x12) n 0
      simp only [show BitVec.ofNat 64 (8*0) = 0#64 by rfl,BitVec.add_zero,Nat.add_zero] at first
      rw [first]
      simp only [normWord,show 8*(2*n+1) = 8*(2*n)+8 by omega,BitVec.ofNat_add,BitVec.add_assoc]
    · have src : (normalizeValues t).readReg64 .x11 = t.readReg64 .x11+16#64 := by
        simp (config := {decide := true}) [normalizeValues,State.setPC,State.setMem,State.readReg64,
          State.writeReg64,RegFile.read,RegFile.write,Reg.x9,Reg.x10,Reg.x11,Reg.x12]
      rw [src,prior.src,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · have dst : (normalizeValues t).readReg64 .x12 = t.readReg64 .x12+16#64 := by
        simp (config := {decide := true}) [normalizeValues,State.setPC,State.setMem,State.readReg64,
          State.writeReg64,RegFile.read,RegFile.write,Reg.x9,Reg.x10,Reg.x11,Reg.x12]
      rw [dst,prior.dst,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

end Crypto.BlsPsi2.ARM64
