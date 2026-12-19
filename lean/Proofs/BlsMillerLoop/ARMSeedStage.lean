import Proofs.BlsMillerLoop.ARMSeedSites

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
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries)
open Crypto.BlsFp12CyclotomicPow.ARM64 (writeZeroEvents)

def xyStart (s : Arm64.State) := runDecoded (xySetup) s
def xyStage (s : Arm64.State) := runDecoded (List.replicate 12 pairCopy).flatten (xyStart s)
def xyEvents (s : Arm64.State) := decodedEvents (xySetup) s ++
    pairEventsSeries 12 (xyStart s).pc (xyStart s).sp (pairSource (xyStart s)) (pairTarget (xyStart s))

theorem xy_path {base : Word} {s : Arm64.State} (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = base + BitVec.ofNat 64 52)
    (a : CopyAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
      (s.readReg64 .x25 + 288#64) (s.readReg64 .x25) 36) :
    Path base s (xyEvents s) (xyStage s) ∧
    SeedBlock s (xyStage s) (8#64 + 96#64) (copyWords (memory s) (s.readReg64 .x25 + 288#64) (s.readReg64 .x25) 24) := by
  let t := xyStart s
  obtain ⟨h,fromEq,toEq⟩ := prepare_xy s
  have mem : t.mem = s.mem := h.mem
  have next : t.pc = base + BitVec.ofNat 64 60 := by
    unfold t xyStart
    rw [h.pc,pc,BitVec.add_assoc]
    rfl
  have front := fragment_exact loaded xy_checks.1 pc (h.live.trans live)
  have rights : CopyAccess (fun p => t.mem.canRead p 1 = true) (fun p => t.mem.canWrite p 1 = true) (pairTarget t) (pairSource t) 24 := by
    have ds : pairTarget t = (s.readReg64 .x25 + 288#64) := toEq
    have ss : pairSource t = (s.readReg64 .x25) := fromEq
    rw [mem,ds,ss]
    exact a.shorter (by decide)
  have g := paired_copy t 12 rights
  have back := fragment_exact (front.keeps_code loaded) xy_checks.2 next (g.live.trans (h.live.trans live))
  rw [pair_events (runDecoded (xySetup) s) 12 rights] at back
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g

  have ds : pairTarget t = (s.readReg64 .x25 + 288#64) := toEq
  have ss : pairSource t = (s.readReg64 .x25) := fromEq
  rw [mem,ds,ss] at result
  exact result

def limbStart (acc : Bool) (s : Arm64.State) := runDecoded (limbSetup acc) s
def limbStage (acc : Bool) (s : Arm64.State) := runDecoded (List.replicate 3 pairCopy).flatten (limbStart acc s)
def limbEvents (acc : Bool) (s : Arm64.State) := decodedEvents (limbSetup acc) s ++
    pairEventsSeries 3 (limbStart acc s).pc (limbStart acc s).sp (pairSource (limbStart acc s)) (pairTarget (limbStart acc s))

theorem limb_path {base : Word} {s : Arm64.State} (acc : Bool) (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = base + BitVec.ofNat 64 (oneSite acc))
    (a : CopyAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
      (seedDest acc s) (poolAddr base) 6) :
    Path base s (limbEvents acc s) (limbStage acc s) ∧
    SeedBlock s (limbStage acc s) (limbWidth acc + 24#64) (copyWords (memory s) (seedDest acc s) (poolAddr base) 6) := by
  let t := limbStart acc s
  obtain ⟨h,fromEq,toEq⟩ := prepare_limb s acc base pc
  have mem : t.mem = s.mem := h.mem
  have next : t.pc = base + BitVec.ofNat 64 (limbSite acc) := by
    unfold t limbStart
    rw [h.pc,pc,BitVec.add_assoc,(seed_sites acc).1]

  have front := fragment_exact loaded (one_checks acc).1 pc (h.live.trans live)
  have rights : CopyAccess (fun p => t.mem.canRead p 1 = true) (fun p => t.mem.canWrite p 1 = true) (pairTarget t) (pairSource t) 6 := by
    have ds : pairTarget t = (seedDest acc s) := toEq
    have ss : pairSource t = (poolAddr base) := fromEq
    rw [mem,ds,ss]
    exact a
  have g := paired_copy t 3 rights
  have back := fragment_exact (front.keeps_code loaded) (one_checks acc).2.1 next (g.live.trans (h.live.trans live))
  rw [pair_events (runDecoded (limbSetup acc) s) 3 rights] at back
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g

  have ds : pairTarget t = (seedDest acc s) := toEq
  have ss : pairSource t = (poolAddr base) := fromEq
  rw [mem,ds,ss] at result
  exact result

def clearStart (acc : Bool) (s : Arm64.State) := runDecoded (clearSetup acc) s
def clearStage (acc : Bool) (s : Arm64.State) := runDecoded (List.replicate (zeroPairs acc) zeroPair) (clearStart acc s)
def clearEvents (acc : Bool) (s : Arm64.State) := decodedEvents (clearSetup acc) s ++
    writeZeroEvents (zeroPairs acc) (clearStart acc s).pc (clearStart acc s).sp (pairTarget (clearStart acc s))

theorem clear_path {base : Word} {s : Arm64.State} (acc : Bool) (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = base + BitVec.ofNat 64 (clearSite acc))
    (v : (copiedRegion (seedDest acc s + 48#64) (clearCount acc)).Valid)
    (wr : Allows (fun p => s.mem.canWrite p 1 = true) (copiedRegion (seedDest acc s + 48#64) (clearCount acc))) :
    Path base s (clearEvents acc s) (clearStage acc s) ∧
    SeedBlock s (clearStage acc s) (clearWidth acc + BitVec.ofNat 64 (4 * zeroPairs acc)) (writeWords (memory s) (seedDest acc s + 48#64) (fun _ => 0#64) (clearCount acc)) := by
  let t := clearStart acc s
  obtain ⟨h,toEq⟩ := prepare_clear s acc
  have mem : t.mem = s.mem := h.mem
  have next : t.pc = base + BitVec.ofNat 64 (zeroSite acc) := by
    unfold t clearStart
    rw [h.pc,pc,BitVec.add_assoc,(seed_sites acc).2.2.1]

  have front := fragment_exact loaded (one_checks acc).2.2.1 pc (h.live.trans live)
  have countEq : 2 * zeroPairs acc = clearCount acc := by cases acc <;> rfl
  have ds : pairTarget t = (seedDest acc s + 48#64) := toEq
  have valid : (copiedRegion (pairTarget t) (2 * zeroPairs acc)).Valid := by
    rw [ds,countEq]
    exact v
  have writable : Allows (fun p => t.mem.canWrite p 1 = true) (copiedRegion (pairTarget t) (2 * zeroPairs acc)) := by
    rw [mem,ds,countEq]
    exact wr
  have g := paired_zero t (zeroPairs acc) valid writable
  have back := fragment_exact (front.keeps_code loaded) (one_checks acc).2.2.2 next (g.live.trans (h.live.trans live))
  rw [clear_events (runDecoded (clearSetup acc) s) (zeroPairs acc) valid writable] at back
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g

  rw [mem,ds,countEq] at result
  exact result

#print axioms xy_path
#print axioms limb_path
#print axioms clear_path

end Crypto.BlsMillerLoop.ARM64
