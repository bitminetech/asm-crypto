import Proofs.BlsPairingCheck.ARMSeedSetup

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
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.ARM64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries)
open Crypto.BlsFp12CyclotomicPow.ARM64 (writeZeroEvents)
open Crypto.BlsMillerLoop.ARM64 (paired_copy paired_zero pair_events clear_events)

def limbStart (s : Arm64.State) := runDecoded limbSetup s
def limbStage (s : Arm64.State) := runDecoded (List.replicate 3 pairCopy).flatten (limbStart s)
def limbEvents (s : Arm64.State) := decodedEvents limbSetup s ++
    pairEventsSeries 3 (limbStart s).pc (limbStart s).sp (pairSource (limbStart s)) (pairTarget (limbStart s))

theorem limb_path {base : Word} {s : Arm64.State} (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = base + BitVec.ofNat 64 52)
    (a : CopyAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
      (seedDest s) (oneBase base) 6) :
    Path base s (limbEvents s) (limbStage s) ∧
    SeedBlock s (limbStage s) (12#64 + 24#64) (copyWords (memory s) (seedDest s) (oneBase base) 6) := by
  let t := limbStart s
  obtain ⟨h,fromEq,toEq⟩ := prepare_limb s base pc
  have mem : t.mem = s.mem := h.mem
  have next : t.pc = base + BitVec.ofNat 64 64 := by
    unfold t limbStart
    rw [h.pc,pc,BitVec.add_assoc]
    rfl

  have front := fragment_exact loaded seed_checked.1 pc (h.live.trans live)
  have rights : CopyAccess (fun p => t.mem.canRead p 1 = true) (fun p => t.mem.canWrite p 1 = true) (pairTarget t) (pairSource t) 6 := by
    have ds : pairTarget t = (seedDest s) := toEq
    have ss : pairSource t = (oneBase base) := fromEq
    rw [mem,ds,ss]
    exact a
  have g := paired_copy t 3 rights
  have back := fragment_exact (front.keeps_code loaded) seed_checked.2.1 next (g.live.trans (h.live.trans live))
  rw [pair_events (runDecoded limbSetup s) 3 rights] at back
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g

  have ds : pairTarget t = (seedDest s) := toEq
  have ss : pairSource t = (oneBase base) := fromEq
  rw [mem,ds,ss] at result
  exact result

def clearStart (s : Arm64.State) := runDecoded clearSetup s
def clearStage (s : Arm64.State) := runDecoded (List.replicate 33 zeroPair) (clearStart s)
def clearEvents (s : Arm64.State) := decodedEvents clearSetup s ++
    writeZeroEvents 33 (clearStart s).pc (clearStart s).sp (pairTarget (clearStart s))

theorem clear_path {base : Word} {s : Arm64.State} (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = base + BitVec.ofNat 64 88)
    (v : (copiedRegion (seedDest s + 48#64) 66).Valid)
    (wr : Allows (fun p => s.mem.canWrite p 1 = true) (copiedRegion (seedDest s + 48#64) 66)) :
    Path base s (clearEvents s) (clearStage s) ∧
    SeedBlock s (clearStage s) (4#64 + BitVec.ofNat 64 (4 * 33)) (writeWords (memory s) (seedDest s + 48#64) (fun _ => 0#64) 66) := by
  let t := clearStart s
  obtain ⟨h,toEq⟩ := prepare_clear s
  have mem : t.mem = s.mem := h.mem
  have next : t.pc = base + BitVec.ofNat 64 92 := by
    unfold t clearStart
    rw [h.pc,pc,BitVec.add_assoc]
    rfl

  have front := fragment_exact loaded seed_checked.2.2.1 pc (h.live.trans live)
  have countEq : 2 * 33 = 66 := by rfl
  have ds : pairTarget t = (seedDest s + 48#64) := toEq
  have valid : (copiedRegion (pairTarget t) (2 * 33)).Valid := by
    rw [ds,countEq]
    exact v
  have writable : Allows (fun p => t.mem.canWrite p 1 = true) (copiedRegion (pairTarget t) (2 * 33)) := by
    rw [mem,ds,countEq]
    exact wr
  have g := paired_zero t 33 valid writable
  have back := fragment_exact (front.keeps_code loaded) seed_checked.2.2.2 next (g.live.trans (h.live.trans live))
  rw [clear_events (runDecoded clearSetup s) 33 valid writable] at back
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g

  rw [mem,ds,countEq] at result
  exact result

#print axioms limb_path
#print axioms clear_path

end Crypto.BlsPairingCheck.ARM64
