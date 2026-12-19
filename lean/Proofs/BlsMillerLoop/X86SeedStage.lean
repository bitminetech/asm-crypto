import Proofs.BlsMillerLoop.X86SeedSites
import Proofs.BlsMillerLoop.X86SeedPublic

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
variable [FeatureProfile]

def xyStart (s : X86.Cpu) := execute (xySetup) s
def xyStage (s : X86.Cpu) := execute (List.replicate 24 copyWord).flatten (xyStart s)
def xyEvents (s : X86.Cpu) := observations (xySetup) s ++ observations (List.replicate 24 copyWord).flatten (xyStart s)

theorem xy_path {start : Cpu} {auth : Authority} {s : X86.Cpu} (live : s.ms = none)
    (loaded : Placed start s auth) (pc : s.rip = start.rip + BitVec.ofNat 64 33)
    (a : CopyAccess (CanRead auth) (CanWrite auth)
      (s.regs.get .r15 + 288#64) (s.regs.get .r15) 36) :
    LinkedReplay (wrapper start.rip) auth s (xyEvents s) (xyStage s) ∧
    SeedBlock s (xyStage s) (10#64 + 336#64) (copyWords (memory s) (s.regs.get .r15 + 288#64) (s.regs.get .r15) 24) := by
  let t := xyStart s
  obtain ⟨h,fromEq,toEq⟩ := prepare_xy s live
  have next : t.rip = start.rip + BitVec.ofNat 64 43 := by
    unfold t xyStart
    rw [h.pc,pc,BitVec.add_assoc]
    rfl
  have front := scalar_observations xy_checks.1 pc (xy_allows auth s) h.live loaded
  have rights : CopyAccess (CanRead auth) (CanWrite auth) (dst t) (src t) 36 := by
    have ds : dst t = (s.regs.get .r15 + 288#64) := toEq
    have ss : src t = (s.regs.get .r15) := fromEq
    rw [ds,ss]
    exact a
  have g := xy_copy t h.live rights
  have back := scalar_observations xy_checks.2 next (xy_grants t auth h.live rights 24 (by decide)) g.live (LinkedReplay.placed front loaded)
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g
  have initial : memory t = memory s := h.mem
  have ds : dst t = (s.regs.get .r15 + 288#64) := toEq
  have ss : src t = (s.regs.get .r15) := fromEq
  rw [initial,ds,ss] at result
  exact result

def limbStart (acc : Bool) (s : X86.Cpu) := execute (limbSetup acc) s
def limbStage (acc : Bool) (s : X86.Cpu) := execute ((List.range 6).map copyOneWord).flatten (limbStart acc s)
def limbEvents (acc : Bool) (s : X86.Cpu) := observations (limbSetup acc) s ++ observations ((List.range 6).map copyOneWord).flatten (limbStart acc s)

theorem limb_path {start : Cpu} {auth : Authority} {s : X86.Cpu} (acc : Bool) (live : s.ms = none)
    (loaded : Placed start s auth) (pc : s.rip = start.rip + BitVec.ofNat 64 (oneSite acc))
    (a : CopyAccess (CanRead auth) (CanWrite auth)
      (seedDest acc s) (poolAddr start.rip) 6) :
    LinkedReplay (wrapper start.rip) auth s (limbEvents acc s) (limbStage acc s) ∧
    SeedBlock s (limbStage acc s) (limbWidth acc + 46#64) (copyWords (memory s) (seedDest acc s) (poolAddr start.rip) 6) := by
  let t := limbStart acc s
  obtain ⟨h,fromEq,toEq⟩ := prepare_limb s live acc start.rip pc
  have next : t.rip = start.rip + BitVec.ofNat 64 (limbSite acc) := by
    unfold t limbStart
    rw [h.pc,pc,BitVec.add_assoc,(seed_sites acc).1]

  have front := scalar_observations (one_checks acc).1 pc (limb_allows auth s acc) h.live loaded
  have rights : CopyAccess (CanRead auth) (CanWrite auth) (dst t) (src t) 6 := by
    have ds : dst t = (seedDest acc s) := toEq
    have ss : src t = (poolAddr start.rip) := fromEq
    rw [ds,ss]
    exact a
  have g := limb_copy t h.live rights
  have back := scalar_observations (one_checks acc).2.1 next (limb_grants h.live rights) g.live (LinkedReplay.placed front loaded)
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g
  have initial : memory t = memory s := h.mem
  have ds : dst t = (seedDest acc s) := toEq
  have ss : src t = (poolAddr start.rip) := fromEq
  rw [initial,ds,ss] at result
  exact result

def clearStart (acc : Bool) (s : X86.Cpu) := execute (clearSetup acc) s
def clearStage (acc : Bool) (s : X86.Cpu) := execute (List.replicate (clearCount acc) zeroWord).flatten (clearStart acc s)
def clearEvents (acc : Bool) (s : X86.Cpu) := observations (clearSetup acc) s ++ observations (List.replicate (clearCount acc) zeroWord).flatten (clearStart acc s)

theorem clear_path {start : Cpu} {auth : Authority} {s : X86.Cpu} (acc : Bool) (live : s.ms = none)
    (loaded : Placed start s auth) (pc : s.rip = start.rip + BitVec.ofNat 64 (clearSite acc))
    (v : (copiedRegion (seedDest acc s + 48#64) (clearCount acc)).Valid)
    (wr : Allows (CanWrite auth) (copiedRegion (seedDest acc s + 48#64) (clearCount acc))) :
    LinkedReplay (wrapper start.rip) auth s (clearEvents acc s) (clearStage acc s) ∧
    SeedBlock s (clearStage acc s) (clearWidth acc + BitVec.ofNat 64 (7 * clearCount acc)) (writeWords (memory s) (seedDest acc s + 48#64) (fun _ => 0#64) (clearCount acc)) := by
  let t := clearStart acc s
  obtain ⟨h,toEq,zero⟩ := prepare_clear s live acc
  have next : t.rip = start.rip + BitVec.ofNat 64 (zeroSite acc) := by
    unfold t clearStart
    rw [h.pc,pc,BitVec.add_assoc,(seed_sites acc).2.2.1]

  have front := scalar_observations (one_checks acc).2.2.1 pc (clear_allows auth s acc) h.live loaded
  have ds : t.regs.get .rcx = (seedDest acc s + 48#64) := toEq
  have valid : (copiedRegion (t.regs.get .rcx) (clearCount acc)).Valid := by
    rw [ds]
    exact v
  have writable : Allows (CanWrite auth) (copiedRegion (t.regs.get .rcx) (clearCount acc)) := by
    rw [ds]
    exact wr
  have g := zero_fill t h.live zero (clearCount acc)
  have back := scalar_observations (one_checks acc).2.2.2 next (clear_grants h.live zero _ valid writable) g.live (LinkedReplay.placed front loaded)
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g
  have initial : memory t = memory s := h.mem

  rw [initial,ds] at result
  exact result

#print axioms xy_path
#print axioms limb_path
#print axioms clear_path

end Crypto.BlsMillerLoop.X86_64
