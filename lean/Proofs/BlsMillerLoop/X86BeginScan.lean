import Proofs.BlsMillerLoop.X86Restart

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
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.X86_64 (byteView_write64)

omit [FeatureProfile] in
theorem restart_grants (live : s.ms = none)
    (write : ∀ j < 8, CanWrite auth (s.regs.get .rsp + BitVec.ofNat 64 j)) :
    Grants auth beginPass s := by
  refine ⟨⟨[],rfl,by simp⟩,⟨[⟨true,s.regs.get .rsp,8⟩],?_,?_⟩,trivial⟩
  · have eq : X86.step (move .r15 .rbp) s =
        {s with regs := s.regs.set .r15 (s.regs.get .rbp),rip := s.rip + 3#64} :=
      Crypto.BlsFp2Neg.X86_64.move_effect s _ _ live
    rw [eq]
    simp (config := {decide := true}) [observed,saveWord,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Regs.get_set_ne]
  · intro e h p hp
    simp only [List.mem_singleton] at h
    subst e
    obtain ⟨j,hj,rfl⟩ := hp
    exact write j hj

theorem Engine.beginScan (e : Engine start auth b k m s)
    (pos : s.rip = start.rip + BitVec.ofNat 64 (passStart add))
    (val : Holds b (memory s) v) :
    Path start auth s (restartEvents s) (restart s) ∧
    Scan start auth b k m add [] v.rows v.acc (restart s) ∧ InPass s (restart s) ∧
    PassFrame b k (memory s) (memory (restart s)) := by
  have a := e.active
  have r := restart_effect e.args a.live
  have layout := a.layout
  have own : k.link ≤ k.own := by omega
  have room : 8 ≤ k.own := by omega
  have write := (counter_grants a.access a.top a.fits room).2
  have effect := r.write a.top a.fits room layout.1
  have frame := effect.passFrame b a.fits own
  have path : Path start auth s (restartEvents s) (restart s) :=
    .wrapper (scalar_observations (restart_checked add) pos (restart_grants a.live write) r.live a.placed)
  have active := a.advance path r.stack r.live frame.fixed
  refine ⟨path,⟨e.after active path r.regs.fixed frame,r.row,?_,?_⟩,r.regs,frame⟩
  · rw [r.pc,pos,scanPC,List.length_nil,if_pos a.access.frame.buffers.nonempty,BitVec.add_assoc]
    cases add <;> rfl
  · exact effect.holds a.fits own a.access.frame val

#print axioms restart_grants
#print axioms Engine.beginScan

end Crypto.BlsMillerLoop.X86_64
