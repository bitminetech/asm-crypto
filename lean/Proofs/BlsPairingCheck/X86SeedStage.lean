import Proofs.BlsPairingCheck.X86SeedSetup

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.X86_64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord)
open Crypto.BlsMillerLoop.X86_64 (relative_one)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsMillerLoop.X86_64 (limb_grants clear_grants zero_fill limb_copy)

omit [FeatureProfile] in
theorem limb_allows (a : Authority) (s : X86.Cpu) :
    Crypto.BlsFp12CyclotomicPow.X86_64.Grants a limbSetup s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

omit [FeatureProfile] in
theorem clear_allows (a : Authority) (s : X86.Cpu) :
    Crypto.BlsFp12CyclotomicPow.X86_64.Grants a clearSetup s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def limbStart (s : X86.Cpu) := execute limbSetup s
def limbStage (s : X86.Cpu) := execute ((List.range 6).map copyOneWord).flatten (limbStart s)
def limbEvents (s : X86.Cpu) := observations limbSetup s ++ observations ((List.range 6).map copyOneWord).flatten (limbStart s)

theorem limb_path {start : Cpu} {auth : Authority} {s : X86.Cpu} (live : s.ms = none)
    (loaded : Placed start s auth) (pc : s.rip = start.rip + BitVec.ofNat 64 33)
    (a : CopyAccess (CanRead auth) (CanWrite auth)
      (seedDest s) (oneBase start.rip) 6) :
    LinkedReplay (wrapper start.rip) auth s (limbEvents s) (limbStage s) ∧
    SeedBlock s (limbStage s) (11#64 + 46#64) (copyWords (memory s) (seedDest s) (oneBase start.rip) 6) := by
  let t := limbStart s
  obtain ⟨h,fromEq,toEq⟩ := prepare_limb s live start.rip pc
  have next : t.rip = start.rip + BitVec.ofNat 64 44 := by
    unfold t limbStart
    rw [h.pc,pc,BitVec.add_assoc]
    rfl

  have front := scalar_observations seed_checked.1 pc (limb_allows auth s) h.live loaded
  have rights : CopyAccess (CanRead auth) (CanWrite auth) (dst t) (src t) 6 := by
    have ds : dst t = (seedDest s) := toEq
    have ss : src t = (oneBase start.rip) := fromEq
    rw [ds,ss]
    exact a
  have g := limb_copy t h.live rights
  have back := scalar_observations seed_checked.2.1 next (limb_grants h.live rights) g.live (LinkedReplay.placed front loaded)
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g
  have initial : memory t = memory s := h.mem
  have ds : dst t = (seedDest s) := toEq
  have ss : src t = (oneBase start.rip) := fromEq
  rw [show BlsMillerLoop.X86_64.memory t = memory s from initial,ds,ss] at result
  exact result

def clearStart (s : X86.Cpu) := execute clearSetup s
def clearStage (s : X86.Cpu) := execute (List.replicate 66 zeroWord).flatten (clearStart s)
def clearEvents (s : X86.Cpu) := observations clearSetup s ++ observations (List.replicate 66 zeroWord).flatten (clearStart s)

theorem clear_path {start : Cpu} {auth : Authority} {s : X86.Cpu} (live : s.ms = none)
    (loaded : Placed start s auth) (pc : s.rip = start.rip + BitVec.ofNat 64 90)
    (v : (copiedRegion (seedDest s + 48#64) 66).Valid)
    (wr : Allows (CanWrite auth) (copiedRegion (seedDest s + 48#64) 66)) :
    LinkedReplay (wrapper start.rip) auth s (clearEvents s) (clearStage s) ∧
    SeedBlock s (clearStage s) (6#64 + BitVec.ofNat 64 (7 * 66)) (writeWords (memory s) (seedDest s + 48#64) (fun _ => 0#64) 66) := by
  let t := clearStart s
  obtain ⟨h,toEq,zero⟩ := prepare_clear s live
  have next : t.rip = start.rip + BitVec.ofNat 64 96 := by
    unfold t clearStart
    rw [h.pc,pc,BitVec.add_assoc]
    rfl

  have front := scalar_observations seed_checked.2.2.1 pc (clear_allows auth s) h.live loaded
  have ds : t.regs.get .rcx = (seedDest s + 48#64) := toEq
  have valid : (copiedRegion (t.regs.get .rcx) 66).Valid := by
    rw [ds]
    exact v
  have writable : Allows (CanWrite auth) (copiedRegion (t.regs.get .rcx) 66) := by
    rw [ds]
    exact wr
  have g := zero_fill t h.live zero 66
  have back := scalar_observations seed_checked.2.2.2 next (clear_grants h.live zero _ valid writable) g.live (LinkedReplay.placed front loaded)
  refine ⟨front.append back,?_⟩
  have result := h.thenBlock g
  have initial : memory t = memory s := h.mem

  rw [show BlsMillerLoop.X86_64.memory t = memory s from initial,ds] at result
  exact result

#print axioms limb_allows
#print axioms clear_allows
#print axioms limb_path
#print axioms clear_path

end Crypto.BlsPairingCheck.X86_64
