import Proofs.BlsMillerLoop.X86SeedStage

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

open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)

attribute [local irreducible] xyStage limbStage clearStage

def oneStage (acc : Bool) (s : X86.Cpu) := clearStage acc (limbStage acc s)
def oneEvents (acc : Bool) (s : X86.Cpu) := limbEvents acc s ++ clearEvents acc (limbStage acc s)
def oneWidth (acc : Bool) : Word := if acc then 524#64 else 111#64

def oneMemory (acc : Bool) (m : Arm64.Memory) (dst src : Word) :=
  writeWords (copyWords m dst src 6) (dst + 48#64) (fun _ => 0#64) (clearCount acc)

def LimbProgress (acc : Bool) (s : X86.Cpu) :=
  ∃ m, SeedBlock s (limbStage acc s) (limbWidth acc + 46#64) m

def RowProgress (s : X86.Cpu) :=
  (∃ m, SeedBlock s (xyStage s) 346#64 m) ∧ LimbProgress false (xyStage s)

theorem one_path {start : Cpu} {auth : Authority} {s : X86.Cpu} (acc : Bool) (live : s.ms = none)
    (loaded : Placed start s auth) (pc : s.rip = start.rip + BitVec.ofNat 64 (oneSite acc))
    (a : OneAccess (CanRead auth) (CanWrite auth)
      (seedDest acc s) (poolAddr start.rip) (clearCount acc)) :
    LinkedReplay (wrapper start.rip) auth s (oneEvents acc s) (oneStage acc s) ∧
    LimbProgress acc s ∧ SeedBlock s (oneStage acc s) (oneWidth acc)
      (oneMemory acc (memory s) (seedDest acc s) (poolAddr start.rip)) := by
  obtain ⟨front,h⟩ := limb_path acc live loaded pc a.first
  have next : (limbStage acc s).rip = start.rip + BitVec.ofNat 64 (clearSite acc) := by
    rw [h.pc,pc,BitVec.add_assoc]
    cases acc <;> rfl
  have dest := h.kept.dest acc
  have valid := a.tail
  rw [← dest] at valid
  have wr : Allows (CanWrite auth)
      (copiedRegion (seedDest acc (limbStage acc s)+48#64) (clearCount acc)) := by
    rw [dest]
    exact a.clear
  obtain ⟨back,g⟩ := clear_path acc h.live (LinkedReplay.placed front loaded) next valid wr
  have out := h.thenBlock g
  rw [dest,h.mem] at out
  refine ⟨front.append back,⟨_,h⟩,?_⟩
  cases acc <;> exact out

def rowStage (s : X86.Cpu) := oneStage false (xyStage s)
def rowEvents (s : X86.Cpu) := xyEvents s ++ oneEvents false (xyStage s)

variable {start : Cpu} {auth : Authority} {s : X86.Cpu} {b : Buffers} {k : Stack} {i : Nat} {xs : List Pair}

theorem seed_row (live : s.ms = none)
    (loaded : Placed start s auth) (pc : s.rip = start.rip + BitVec.ofNat 64 33)
    (access : BlsMillerLoop.Access b k.full (CanRead auth) (CanWrite auth))
    (pool : OnePool b k (memory s) (poolAddr start.rip))
    (rd : Allows (CanRead auth) (copiedRegion (poolAddr start.rip) 6))
    (fits : k.fits) (idx : i < b.count) (row : s.regs.get .r15 = b.row i)
    (state : Seeded b xs (memory s) i) :
    LinkedReplay (wrapper start.rip) auth s (rowEvents s) (rowStage s) ∧
    RowProgress s ∧ SeedBlock s (rowStage s) 457#64 (seedMemory (memory s) (b.row i) (poolAddr start.rip)) ∧
    Impact b k (memory s) (memory (rowStage s)) ∧ Seeded b xs (memory (rowStage s)) (i+1) := by
  obtain ⟨front,h⟩ := xy_path live loaded pc (by rw [row];exact access.xy idx)
  have init := access.z pool rd idx
  have next : (xyStage s).rip = start.rip + BitVec.ofNat 64 (oneSite false) := by
    rw [h.pc,pc,BitVec.add_assoc]
    rfl
  have dest : seedDest false (xyStage s) = b.row i + 480#64 := by
    rw [h.kept.dest]
    exact congrArg (· + 480#64) row
  have rights : OneAccess (CanRead auth) (CanWrite auth)
      (seedDest false (xyStage s)) (poolAddr start.rip) (clearCount false) := by
    rw [dest]
    exact init
  obtain ⟨back,prog,g⟩ := one_path false h.live (LinkedReplay.placed front loaded) next rights
  have out := h.thenBlock g
  rw [dest,h.mem,row] at out
  have result : SeedBlock s (rowStage s) 457#64
      (seedMemory (memory s) (b.row i) (poolAddr start.rip)) := out
  refine ⟨front.append back,⟨⟨_,h⟩,prog⟩,result,?_⟩
  rw [result.mem]
  exact ⟨seed_impact access.frame fits idx,state.step access.frame.buffers idx pool⟩

theorem seed_acc (live : s.ms = none)
    (loaded : Placed start s auth) (pc : s.rip = start.rip + BitVec.ofNat 64 (oneSite true))
    (access : BlsMillerLoop.Access b k.full (CanRead auth) (CanWrite auth))
    (pool : OnePool b k (memory s) (poolAddr start.rip))
    (rd : Allows (CanRead auth) (copiedRegion (poolAddr start.rip) 6))
    (fits : k.fits) (dst : s.regs.get .rbx = b.f)
    (state : Seeded b xs (memory s) b.count) :
    LinkedReplay (wrapper start.rip) auth s (oneEvents true s) (oneStage true s) ∧
    LimbProgress true s ∧ SeedBlock s (oneStage true s) (oneWidth true) (initializeOne (memory s) b.f (poolAddr start.rip)) ∧
    Impact b k (memory s) (memory (oneStage true s)) ∧
    Holds b (memory (oneStage true s)) (BlsMillerLoop.start xs) := by
  have dest : seedDest true s = b.f := dst
  obtain ⟨trace,prog,g⟩ := one_path true live loaded pc (by rw [dest];exact access.initial pool rd)
  rw [dest] at g
  have result : SeedBlock s (oneStage true s) (oneWidth true)
      (initializeOne (memory s) b.f (poolAddr start.rip)) := g
  refine ⟨trace,prog,result,?_⟩
  rw [result.mem]
  exact ⟨initial_impact access.frame fits,state.finish access.frame.buffers pool⟩

#print axioms one_path
#print axioms seed_row
#print axioms seed_acc

end Crypto.BlsMillerLoop.X86_64
