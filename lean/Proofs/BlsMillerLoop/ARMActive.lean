import Proofs.BlsMillerLoop.ARMSweepPublic

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)

variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}

theorem keep_read (path : Path base s es t) (p : Word) (n : Nat) (h : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact h
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep op => exact BlsFp6Mul.ARM64.local_readable _ op _ p n h
    | call => exact h
    | pure effect => rwa [effect.keepsMemory]

theorem keep_write (path : Path base s es t) (p : Word) (n : Nat) (h : s.mem.canWrite p n = true) :
    t.mem.canWrite p n = true := by
  unfold Arm64.Memory.canWrite at *
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  rw [path.keeps_permissions]
  exact (allPerm_true_iff _ _ _ _).mp h i hi

structure Active (base : Word) (b : Buffers) (k : Stack) (s : Arm64.State) : Prop where
  access : BlsMillerLoop.Access b k.full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  placed : (program base).CodeLoaded s.mem
  fits : k.fits
  top : s.sp = k.body
  layout : k.link = 0 ∧ k.own = 96
  live : s.status = .Running

theorem Active.advance (h : Active base b k s) (path : Path base s es t)
    (top : t.sp = s.sp) (ok : t.status = .Running) :
    Active base b k t := by
  exact ⟨⟨h.access.frame,fun p hit => keep_read path p 1 (h.access.reads p hit),
    fun p hit => keep_write path p 1 (h.access.writes p hit)⟩,
    path.keeps_code h.placed,h.fits,top.trans h.top,h.layout,ok⟩

#print axioms keep_read
#print axioms keep_write
#print axioms Active.advance

end Crypto.BlsMillerLoop.ARM64
