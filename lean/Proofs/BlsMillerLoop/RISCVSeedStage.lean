import Proofs.BlsMillerLoop.RISCVSeedSites

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)

def xyStart (s : Crypto.RISCV64.CPU) := execute (xySetup) s
def xyStage (s : Crypto.RISCV64.CPU) := loop copyCycle 24 (xyStart s)
def xyEvents (s : Crypto.RISCV64.CPU) := observations (xySetup) s ++ loopObservations copyCycle 24 (xyStart s)

theorem xy_path {start : CPU} {s : Crypto.RISCV64.CPU}
    (loaded : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 40)
    (a : CopyAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
      (s.reg 23 + 288#64) (s.reg 23) 36)
    (aligned : (s.reg 23 + 288#64).toNat % 8 = 0) (source : (s.reg 23).toNat % 8 = 0) :
    LinkedReplay start.pc s (xyEvents s) (xyStage s) ∧
    SeedBlock s (xyStage s) (8#64 + 18#64) (copyWords (memory s) (s.reg 23 + 288#64) (s.reg 23) 24) := by
  let t := xyStart s
  obtain ⟨h,fromEq,toEq,cnt⟩ := prepare_xy s
  have mem : t.mem = s.mem := h.mem
  have next : t.pc = start.pc + BitVec.ofNat 64 48 := by
    unfold t xyStart
    rw [h.pc,pc,BitVec.add_assoc]
    rfl
  have front := fragment_observations xy_checks.1 pc loaded (xy_allows s)
  have rights : CopyAccess (fun p => t.mem.canRead p 1 = true) (fun p => t.mem.canWrite p 1 = true) (t.reg 30) (t.reg 29) 24 := by
    have ds : t.reg 30 = (s.reg 23 + 288#64) := toEq
    have ss : t.reg 29 = (s.reg 23) := fromEq
    rw [mem,ds,ss]
    exact a.shorter (by decide)
  have g := seed_copy t 24 (by decide) (by decide) cnt rights
  have back := copy_run 48 xy_checks.2 (front.keeps_placement loaded) next 24 (by decide) cnt rights
    (by exact (congrArg (fun p : Word => p.toNat % 8) fromEq).trans source)
    (by exact (congrArg (fun p : Word => p.toNat % 8) toEq).trans aligned)
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g

  have ds : t.reg 30 = (s.reg 23 + 288#64) := toEq
  have ss : t.reg 29 = (s.reg 23) := fromEq
  rw [mem,ds,ss] at result
  exact result

def limbStart (acc : Bool) (s : Crypto.RISCV64.CPU) := execute (limbSetup acc) s
def limbStage (acc : Bool) (s : Crypto.RISCV64.CPU) := loop copyCycle 6 (limbStart acc s)
def limbEvents (acc : Bool) (s : Crypto.RISCV64.CPU) := observations (limbSetup acc) s ++ loopObservations copyCycle 6 (limbStart acc s)

theorem limb_path {start : CPU} {s : Crypto.RISCV64.CPU} (acc : Bool)
    (loaded : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 (oneSite acc))
    (a : CopyAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
      (seedDest acc s) (poolAddr start.pc) 6)
    (aligned : (seedDest acc s).toNat % 8 = 0) (source : (poolAddr start.pc).toNat % 8 = 0) :
    LinkedReplay start.pc s (limbEvents acc s) (limbStage acc s) ∧
    SeedBlock s (limbStage acc s) (limbWidth acc + 18#64) (copyWords (memory s) (seedDest acc s) (poolAddr start.pc) 6) := by
  let t := limbStart acc s
  obtain ⟨h,fromEq,toEq,cnt⟩ := prepare_limb s acc start.pc pc
  have mem : t.mem = s.mem := h.mem
  have next : t.pc = start.pc + BitVec.ofNat 64 (limbSite acc) := by
    unfold t limbStart
    rw [h.pc,pc,BitVec.add_assoc,(seed_sites acc).1]

  have front := fragment_observations (one_checks acc).1 pc loaded (limb_allows s acc)
  have rights : CopyAccess (fun p => t.mem.canRead p 1 = true) (fun p => t.mem.canWrite p 1 = true) (t.reg 30) (t.reg 29) 6 := by
    have ds : t.reg 30 = (seedDest acc s) := toEq
    have ss : t.reg 29 = (poolAddr start.pc) := fromEq
    rw [mem,ds,ss]
    exact a
  have g := seed_copy t 6 (by decide) (by decide) cnt rights
  have back := copy_run (limbSite acc) (one_checks acc).2.1 (front.keeps_placement loaded) next 6 (by decide) cnt rights
    (by exact (congrArg (fun p : Word => p.toNat % 8) fromEq).trans source)
    (by exact (congrArg (fun p : Word => p.toNat % 8) toEq).trans aligned)
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g

  have ds : t.reg 30 = (seedDest acc s) := toEq
  have ss : t.reg 29 = (poolAddr start.pc) := fromEq
  rw [mem,ds,ss] at result
  exact result

def clearStart (acc : Bool) (s : Crypto.RISCV64.CPU) := execute (clearSetup acc) s
def clearStage (acc : Bool) (s : Crypto.RISCV64.CPU) := loop zeroCycle (clearCount acc) (clearStart acc s)
def clearEvents (acc : Bool) (s : Crypto.RISCV64.CPU) := observations (clearSetup acc) s ++ loopObservations zeroCycle (clearCount acc) (clearStart acc s)

theorem clear_path {start : CPU} {s : Crypto.RISCV64.CPU} (acc : Bool)
    (loaded : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 (clearSite acc))
    (v : (copiedRegion (seedDest acc s + 48#64) (clearCount acc)).Valid)
    (wr : Allows (fun p => s.mem.canWrite p 1 = true) (copiedRegion (seedDest acc s + 48#64) (clearCount acc)))
    (aligned : (seedDest acc s + 48#64).toNat % 8 = 0) :
    LinkedReplay start.pc s (clearEvents acc s) (clearStage acc s) ∧
    SeedBlock s (clearStage acc s) (clearWidth acc + 12#64) (writeWords (memory s) (seedDest acc s + 48#64) (fun _ => 0#64) (clearCount acc)) := by
  let t := clearStart acc s
  obtain ⟨h,toEq,cnt⟩ := prepare_clear s acc
  have mem : t.mem = s.mem := h.mem
  have next : t.pc = start.pc + BitVec.ofNat 64 (zeroSite acc) := by
    unfold t clearStart
    rw [h.pc,pc,BitVec.add_assoc,(seed_sites acc).2.2.1]

  have front := fragment_observations (one_checks acc).2.2.1 pc loaded (clear_allows s acc)
  have ds : t.reg 30 = (seedDest acc s + 48#64) := toEq
  have valid : (copiedRegion (t.reg 30) (clearCount acc)).Valid := by
    rw [ds]
    exact v
  have writable : Allows (fun p => t.mem.canWrite p 1 = true) (copiedRegion (t.reg 30) (clearCount acc)) := by
    rw [mem,ds]
    exact wr
  have small : clearCount acc ≤ 72 := by cases acc <;> decide
  have pos : 0 < clearCount acc := by cases acc <;> decide
  have g := seed_clear t (clearCount acc) small pos cnt
  have back := zero_run (zeroSite acc) (one_checks acc).2.2.2 (front.keeps_placement loaded) next (clearCount acc) small cnt valid writable
    ((congrArg (fun p : Word => p.toNat % 8) ds).trans aligned)
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g

  rw [mem,ds] at result
  exact result

#print axioms xy_path
#print axioms limb_path
#print axioms clear_path

end Crypto.BlsMillerLoop.RISCV64
