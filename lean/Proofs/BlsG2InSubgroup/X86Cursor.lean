import Proofs.BlsG2InSubgroup.X86Dispatch

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2InSubgroup.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsG2InSubgroupImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

variable {c d : Resources base} {i j : Slot} {r : Region} {n : Site}

open Crypto.X86_64 (byteView_write64 byteView_read64)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state callerStack)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Add.ARM64 (word_store_outside)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)

def Saved (entry s : Cpu) :=
  ∀ p, (entrySaved entry).Contains p → s.mem.read p = (pushedMemory entry 6).read p

structure Cursor (c : Resources base) (i : Nat) (s : Cpu) (e : Trace) extends Stable c s where
  path : Walk base c.authority (scopeAt base c.cpu) c.cpu e s
  pc : s.rip = atIndex base i
  sp : s.regs.get .rsp = activeStack c.cpu
  saved : Saved c.cpu s
  bankEq : bank s = loc c.cpu
  flag : s.regs.get .r13 = c.cpu.regs.get .rsi
  values : Tracks (loc c.cpu) (inputPoint c.cpu) i (byteView s.mem)

def captured (s : Cpu) := enteredCaller s 872#64 7

structure Began (c : Resources base) (s : Cpu) extends Stable c s where
  path : Walk base c.authority (scopeAt base c.cpu) c.cpu (parentTrace capture c.cpu) s
  pc : s.rip = base+17#64
  sp : s.regs.get .rsp = activeStack c.cpu
  saved : Saved c.cpu s
  locationsEq : localSlots s = loc c.cpu
  flag : s.regs.get .rsi = c.cpu.regs.get .rsi

theorem Resources.stackWrite (c : Resources base) : CanWrite (stack c.cpu) c.clip :=
  fun p h => ⟨(c.writes p (.inl h)).1,(c.writes p (.inl h)).2,.inl h⟩

theorem begin_call (c : Resources base) : Began c (captured c.cpu) := by
  have same : execute capture c.cpu = captured c.cpu := caller_enter_execution _ _ _ c.live
  obtain ⟨live,ip,regs,mem⟩ := entered_caller_state c.cpu 872#64 7
  have path := fragment_replay boundary.1 (by simpa using c.pc) c.code c.access
    (capture_grants _ _ c.live c.saved_valid (fun p hit => c.stackWrite p (c.saved_inside p hit)))
    (by rw [same]; exact live.trans c.live)
  rw [same] at path
  refine ⟨⟨live.trans c.live,?_⟩,c.walk path,ip.trans (congrArg (· + 17#64) c.pc),?_,
    fun p _ => by rw [captured,mem],?_,?_⟩
  · intro p away
    have delta := caller_outside_delta _ c.saved_valid p (fun hit => away (.inl (c.saved_inside p hit)))
    have keep := frame_saved_outside .entry c.cpu p delta
    rw [frame_saved_memory] at keep
    rw [captured,mem]; exact keep
  · rw [captured,regs,Regs.get_set_same,callerStack,activeStack];bv_omega
  · unfold loc localSlots
    rw [captured,regs,Regs.get_set_same]
    simp (config := {decide := true}) [Regs.get_set_ne,callerStack,activeStack,BitVec.sub_sub]
  · rw [captured,regs];simp [Regs.get_set_ne]

theorem Stable.input (h : Stable c s) :
    Holds (byteView s.mem) (loc c.cpu .input) (inputPoint c.cpu) := by
  refine c.canonicalInput.holds.preserve (c.layout.valid .input) ?_
  intro p hit
  exact congrArg (fun b => some (none,b))
    (h.outside p (fun e => c.separate p e (.inr (.inr (.inr hit)))))

def first (s : Cpu) := execute savePointers (captured s)
def startEvents (s : Cpu) := parentTrace capture s ++ parentTrace savePointers (captured s)

theorem begin_moves (x : Began c s) :
    Cursor c 0 (execute savePointers s) (parentTrace capture c.cpu ++ parentTrace savePointers s) := by
  have y := move_effect s x.live
  have grants : DataGrants c.clip savePointers s :=
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have path := fragment_replay boundary.2.1 x.pc x.code c.access grants y.live
  refine ⟨⟨y.live,?_⟩,x.path.append (c.walk path),?_,y.sp.trans x.sp,?_,
    y.bankEq.trans x.locationsEq,y.flag.trans x.flag,begin_tracking ?_⟩
  · rw [y.memory];exact x.outside
  · rw [y.pc,x.pc,BitVec.add_assoc];rfl
  · intro p hit;rw [y.memory];exact x.saved p hit
  · rw [y.memory];exact x.toStable.input

theorem initial (c : Resources base) : Cursor c 0 (first c.cpu) (startEvents c.cpu) :=
  begin_moves (begin_call c)

#print axioms initial
end Crypto.BlsG2InSubgroup.X86_64
