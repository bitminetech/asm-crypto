import Proofs.BlsPairingCheck.ARMSetup
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.ARMActive

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

abbrev Trace := List Crypto.ARM64.Imported.InstructionObservation

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}

variable {base : Word}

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


structure Active (start : Arm64.State) (l : Layout) (s : Arm64.State) : Prop where
  access : BlsPairingCheck.Access l (stack start).full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  placed : ∀ i, (programAt start.pc i).CodeLoaded s.mem
  fits : (stack start).fits
  top : s.sp = (stack start).body
  stackAligned : (stack start).child.toNat % 16 = 0
  live : s.status = .Running
  links : ∀ site : Site, (site.linkValue start.pc).toNat % 4 = 0

theorem Active.advance (h : Active start l s) (path : Path start.pc s es t)
    (p : Preserved s t) (_same : Keeps l (stack start).full (memory s) (memory t)) :
    Active start l t :=
  ⟨⟨h.access.frame,fun q hit => keep_read path q 1 (h.access.reads q hit),
    fun q hit => keep_write path q 1 (h.access.writes q hit)⟩,
   fun j => path.keeps_code (h.placed j),h.fits,p.stack.trans h.top,h.stackAligned,p.live.trans h.live,h.links⟩

#print axioms keep_read
#print axioms keep_write
#print axioms Active.advance

end Crypto.BlsPairingCheck.ARM64
