import Proofs.BlsMillerLoop.RISCVSeedStage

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

open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)

attribute [local irreducible] xyStage limbStage clearStage

def oneStage (acc : Bool) (s : Crypto.RISCV64.CPU) := clearStage acc (limbStage acc s)
def oneEvents (acc : Bool) (s : Crypto.RISCV64.CPU) := limbEvents acc s ++ clearEvents acc (limbStage acc s)
def oneWidth (acc : Bool) : Word := if acc then 54#64 else 54#64

def oneMemory (acc : Bool) (m : Arm64.Memory) (dst src : Word) :=
  writeWords (copyWords m dst src 6) (dst + 48#64) (fun _ => 0#64) (clearCount acc)

def LimbProgress (acc : Bool) (s : Crypto.RISCV64.CPU) :=
  ∃ m, SeedBlock s (limbStage acc s) (limbWidth acc + 18#64) m

def RowProgress (s : Crypto.RISCV64.CPU) :=
  (∃ m, SeedBlock s (xyStage s) 26#64 m) ∧ LimbProgress false (xyStage s)

theorem one_path {start : CPU} {s : Crypto.RISCV64.CPU} (acc : Bool)
    (loaded : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 (oneSite acc))
    (a : OneAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
      (seedDest acc s) (poolAddr start.pc) (clearCount acc))
    (aligned : (seedDest acc s).toNat % 8 = 0) (source : (poolAddr start.pc).toNat % 8 = 0) :
    LinkedReplay start.pc s (oneEvents acc s) (oneStage acc s) ∧
    LimbProgress acc s ∧ SeedBlock s (oneStage acc s) (oneWidth acc)
      (oneMemory acc (memory s) (seedDest acc s) (poolAddr start.pc)) := by
  obtain ⟨front,h⟩ := limb_path acc loaded pc a.first aligned source
  have next : (limbStage acc s).pc = start.pc + BitVec.ofNat 64 (clearSite acc) := by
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
  obtain ⟨back,g⟩ := clear_path acc (front.keeps_placement loaded) next valid wr
    (by rw [dest];exact aligned_plus aligned (by decide : 48 % 8 = 0))
  have out := h.thenBlock g
  rw [dest,h.mem] at out
  refine ⟨front.append back,⟨_,h⟩,?_⟩
  cases acc <;> exact out

def rowStage (s : Crypto.RISCV64.CPU) := oneStage false (xyStage s)
def rowEvents (s : Crypto.RISCV64.CPU) := xyEvents s ++ oneEvents false (xyStage s)

variable {start : CPU} {s : Crypto.RISCV64.CPU} {b : Buffers} {k : Stack} {i : Nat} {xs : List Pair}

theorem seed_row
    (loaded : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 40)
    (access : BlsMillerLoop.Access b k.full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (pool : OnePool b k (memory s) (poolAddr start.pc))
    (rd : Allows (fun p => s.mem.canRead p 1 = true) (copiedRegion (poolAddr start.pc) 6))
    (fits : k.fits) (idx : i < b.count) (row : s.reg 23 = b.row i)
    (state : Seeded b xs (memory s) i)
    (aligned : Aligned b) (source : (poolAddr start.pc).toNat % 8 = 0) :
    LinkedReplay start.pc s (rowEvents s) (rowStage s) ∧
    RowProgress s ∧ SeedBlock s (rowStage s) 80#64 (seedMemory (memory s) (b.row i) (poolAddr start.pc)) ∧
    Impact b k (memory s) (memory (rowStage s)) ∧ Seeded b xs (memory (rowStage s)) (i+1) := by
  obtain ⟨front,h⟩ := xy_path loaded pc (by rw [row];exact access.xy idx)
    (by rw [row];exact aligned.state i) (by rw [row];exact aligned.row i)
  have init := access.z pool rd idx
  have next : (xyStage s).pc = start.pc + BitVec.ofNat 64 (oneSite false) := by
    rw [h.pc,pc,BitVec.add_assoc]
    rfl
  have dest : seedDest false (xyStage s) = b.row i + 480#64 := by
    rw [h.kept.dest]
    exact congrArg (· + 480#64) row
  have rights : OneAccess (fun p => (xyStage s).mem.canRead p 1 = true) (fun p => (xyStage s).mem.canWrite p 1 = true)
      (seedDest false (xyStage s)) (poolAddr start.pc) (clearCount false) := by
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
  obtain ⟨back,prog,g⟩ := one_path false (front.keeps_placement loaded) next rights
    (by rw [dest];exact aligned_plus (aligned.row i) (by decide : 480 % 8 = 0)) source
  have out := h.thenBlock g
  rw [dest,h.mem,row] at out
  have result : SeedBlock s (rowStage s) 80#64
      (seedMemory (memory s) (b.row i) (poolAddr start.pc)) := out
  refine ⟨front.append back,⟨⟨_,h⟩,prog⟩,result,?_⟩
  rw [result.mem]
  exact ⟨seed_impact access.frame fits idx,state.step access.frame.buffers idx pool⟩

theorem seed_acc
    (loaded : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 (oneSite true))
    (access : BlsMillerLoop.Access b k.full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (pool : OnePool b k (memory s) (poolAddr start.pc))
    (rd : Allows (fun p => s.mem.canRead p 1 = true) (copiedRegion (poolAddr start.pc) 6))
    (fits : k.fits) (dst : s.reg 9 = b.f)
    (state : Seeded b xs (memory s) b.count)
    (aligned : Aligned b) (source : (poolAddr start.pc).toNat % 8 = 0) :
    LinkedReplay start.pc s (oneEvents true s) (oneStage true s) ∧
    LimbProgress true s ∧ SeedBlock s (oneStage true s) (oneWidth true) (initializeOne (memory s) b.f (poolAddr start.pc)) ∧
    Impact b k (memory s) (memory (oneStage true s)) ∧
    Holds b (memory (oneStage true s)) (BlsMillerLoop.start xs) := by
  have dest : seedDest true s = b.f := dst
  obtain ⟨trace,prog,g⟩ := one_path true loaded pc (by rw [dest];exact access.initial pool rd)
    (by rw [dest];exact aligned.acc) source
  rw [dest] at g
  have result : SeedBlock s (oneStage true s) (oneWidth true)
      (initializeOne (memory s) b.f (poolAddr start.pc)) := g
  refine ⟨trace,prog,result,?_⟩
  rw [result.mem]
  exact ⟨initial_impact access.frame fits,state.finish access.frame.buffers pool⟩

#print axioms one_path
#print axioms seed_row
#print axioms seed_acc

end Crypto.BlsMillerLoop.RISCV64
