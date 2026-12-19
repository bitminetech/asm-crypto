import Proofs.BlsMillerLoop.X86SweepPath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

def Sweep.next (phase : Sweep) (i n : Nat) :=
  if i+1 < n then phase.repeatAt else phase.leaveAt

theorem Sweep.effect (phase : Sweep) {s : X86.Cpu} {b : Buffers} {i : Nat} {base : Word}
    (v : b.Valid) (hi : i < b.count)
    (pos : s.rip = base + BitVec.ofNat 64 phase.bumpAt)
    (row : s.regs.get .r15 = b.row i) (left : counter s = BitVec.ofNat 64 (b.count - i)) (live : s.ms = none)
    (safe : canonical (base + BitVec.ofNat 64 phase.repeatAt) = true) :
    let t := execute bump s
    phase.advance s = {t with rip := base + BitVec.ofNat 64 (phase.next i b.count)} := by
  let t := execute bump s
  have flag : t.flags.zf = true ↔ i+1 = b.count :=
    (next_row v hi row left live).2.2
  obtain ⟨_,_,_,atPC,_,ok,_⟩ := bumped s live
  have here : t.rip = base + BitVec.ofNat 64 phase.branchAt := by
    unfold t
    rw [atPC,pos,BitVec.add_assoc,phase.positions.1]
  have fall : t.rip + BitVec.ofNat 64 phase.width = base + BitVec.ofNat 64 phase.leaveAt := by
    rw [here,BitVec.add_assoc,phase.positions.2.1]
  have back : t.rip + BitVec.ofNat 64 phase.width + (-BitVec.ofNat 64 phase.distance) =
      base + BitVec.ofNat 64 phase.repeatAt := by
    rw [fall,BitVec.add_assoc,phase.positions.2.2]
  change X86.step phase.jump t = {t with rip := _}
  have ready : t.ms = none := ok
  rw [Sweep.jump,step_jcc _ _ ready (fun _ => by rw [back];exact safe)]
  by_cases more : i+1 < b.count
  · have z : t.flags.zf = false := Bool.eq_false_iff.mpr (mt flag.mp (by omega))
    simp only [Cc.eval,z,Sweep.next,if_pos more,Bool.not_false,ite_true,back]
  · have z := flag.mpr (by omega)
    simp [Cc.eval,z,Sweep.next,more,fall]

#print axioms Sweep.effect

end Crypto.BlsMillerLoop.X86_64
