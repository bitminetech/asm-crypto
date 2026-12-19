import Proofs.BlsMillerLoop.ARMSeedStage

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

open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)

attribute [local irreducible] xyStage limbStage clearStage

def oneStage (acc : Bool) (s : Arm64.State) := clearStage acc (limbStage acc s)
def oneEvents (acc : Bool) (s : Arm64.State) := limbEvents acc s ++ clearEvents acc (limbStage acc s)
def oneWidth (acc : Bool) : Word := if acc then 172#64 else 52#64

def oneMemory (acc : Bool) (m : Arm64.Memory) (dst src : Word) :=
  writeWords (copyWords m dst src 6) (dst + 48#64) (fun _ => 0#64) (clearCount acc)

def LimbProgress (acc : Bool) (s : Arm64.State) :=
  ∃ m, SeedBlock s (limbStage acc s) (limbWidth acc + 24#64) m

def RowProgress (s : Arm64.State) :=
  (∃ m, SeedBlock s (xyStage s) 104#64 m) ∧ LimbProgress false (xyStage s)

theorem one_path {base : Word} {s : Arm64.State} (acc : Bool) (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = base + BitVec.ofNat 64 (oneSite acc))
    (a : OneAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
      (seedDest acc s) (poolAddr base) (clearCount acc)) :
    Path base s (oneEvents acc s) (oneStage acc s) ∧
    LimbProgress acc s ∧ SeedBlock s (oneStage acc s) (oneWidth acc)
      (oneMemory acc (memory s) (seedDest acc s) (poolAddr base)) := by
  obtain ⟨front,h⟩ := limb_path acc live loaded pc a.first
  have next : (limbStage acc s).pc = base + BitVec.ofNat 64 (clearSite acc) := by
    rw [h.pc,pc,BitVec.add_assoc]
    cases acc <;> rfl
  have dest := h.kept.dest acc
  have valid := a.tail
  rw [← dest] at valid
  have wr : Allows (fun p => (limbStage acc s).mem.canWrite p 1 = true)
      (copiedRegion (seedDest acc (limbStage acc s)+48#64) (clearCount acc)) := by
    rw [dest]
    intro p hit
    change (memory (limbStage acc s)).canWrite p 1 = true
    rw [h.mem,copyWords,writeWords_canWrite]
    exact a.clear p hit
  obtain ⟨back,g⟩ := clear_path acc (h.live.trans live) (front.keeps_code loaded) next valid wr
  have out := h.thenBlock g
  rw [dest,h.mem] at out
  refine ⟨front.append back,⟨_,h⟩,?_⟩
  cases acc <;> exact out

def rowStage (s : Arm64.State) := oneStage false (xyStage s)
def rowEvents (s : Arm64.State) := xyEvents s ++ oneEvents false (xyStage s)

variable {base : Word} {s : Arm64.State} {b : Buffers} {k : Stack} {i : Nat} {xs : List Pair}

theorem seed_row (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = base + BitVec.ofNat 64 52)
    (access : BlsMillerLoop.Access b k.full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (pool : OnePool b k (memory s) (poolAddr base))
    (rd : Allows (fun p => s.mem.canRead p 1 = true) (copiedRegion (poolAddr base) 6))
    (fits : k.fits) (idx : i < b.count) (row : s.readReg64 .x25 = b.row i)
    (state : Seeded b xs (memory s) i) :
    Path base s (rowEvents s) (rowStage s) ∧
    RowProgress s ∧ SeedBlock s (rowStage s) 156#64 (seedMemory (memory s) (b.row i) (poolAddr base)) ∧
    Impact b k (memory s) (memory (rowStage s)) ∧ Seeded b xs (memory (rowStage s)) (i+1) := by
  obtain ⟨front,h⟩ := xy_path live loaded pc (by rw [row];exact access.xy idx)
  have init := access.z pool rd idx
  have next : (xyStage s).pc = base + BitVec.ofNat 64 (oneSite false) := by
    rw [h.pc,pc,BitVec.add_assoc]
    rfl
  have dest : seedDest false (xyStage s) = b.row i + 480#64 := by
    rw [h.kept.dest]
    exact congrArg (· + 480#64) row
  have rights : OneAccess (fun p => (xyStage s).mem.canRead p 1 = true) (fun p => (xyStage s).mem.canWrite p 1 = true)
      (seedDest false (xyStage s)) (poolAddr base) (clearCount false) := by
    rw [dest]
    refine ⟨⟨init.first.dest,init.first.source,init.first.apart,?_,?_⟩,init.tail,?_⟩
    · intro p hit
      change (memory (xyStage s)).canRead p 1 = true
      rw [h.mem,copyWords]
      exact writeWords_canRead _ _ _ _ _ _ (init.first.reads p hit)
    all_goals
      intro p hit
      change (memory (xyStage s)).canWrite p 1 = true
      rw [h.mem,copyWords,writeWords_canWrite]
      first | exact init.first.writes p hit | exact init.clear p hit
  obtain ⟨back,prog,g⟩ := one_path false (h.live.trans live) (front.keeps_code loaded) next rights
  have out := h.thenBlock g
  rw [dest,h.mem,row] at out
  have result : SeedBlock s (rowStage s) 156#64
      (seedMemory (memory s) (b.row i) (poolAddr base)) := out
  refine ⟨front.append back,⟨⟨_,h⟩,prog⟩,result,?_⟩
  rw [result.mem]
  exact ⟨seed_impact access.frame fits idx,state.step access.frame.buffers idx pool⟩

theorem seed_acc (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = base + BitVec.ofNat 64 (oneSite true))
    (access : BlsMillerLoop.Access b k.full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (pool : OnePool b k (memory s) (poolAddr base))
    (rd : Allows (fun p => s.mem.canRead p 1 = true) (copiedRegion (poolAddr base) 6))
    (fits : k.fits) (dst : s.readReg64 .x19 = b.f)
    (state : Seeded b xs (memory s) b.count) :
    Path base s (oneEvents true s) (oneStage true s) ∧
    LimbProgress true s ∧ SeedBlock s (oneStage true s) (oneWidth true) (initializeOne (memory s) b.f (poolAddr base)) ∧
    Impact b k (memory s) (memory (oneStage true s)) ∧
    Holds b (memory (oneStage true s)) (BlsMillerLoop.start xs) := by
  have dest : seedDest true s = b.f := dst
  obtain ⟨trace,prog,g⟩ := one_path true live loaded pc (by rw [dest];exact access.initial pool rd)
  rw [dest] at g
  have result : SeedBlock s (oneStage true s) (oneWidth true)
      (initializeOne (memory s) b.f (poolAddr base)) := g
  refine ⟨trace,prog,result,?_⟩
  rw [result.mem]
  exact ⟨initial_impact access.frame fits,state.finish access.frame.buffers pool⟩

#print axioms one_path
#print axioms seed_row
#print axioms seed_acc

end Crypto.BlsMillerLoop.ARM64
