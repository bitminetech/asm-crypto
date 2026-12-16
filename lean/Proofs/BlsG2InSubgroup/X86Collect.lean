import Proofs.BlsG2InSubgroup.X86Cursor
import Proofs.BlsG2InSubgroup.Flag
import Proofs.Poly1305.X86AeadEffects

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

open Crypto.BlsG1Add.Standard.X86_64 (clear_register)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)


open Crypto.Poly1305.X86_64 (loadWord load_word_effect data_grants_append execute_append)
open Crypto.BlsG2Mul.Standard.X86_64 (parent_trace_append observes_eq)
open Crypto.ARM64.Imported (DataAccess)

def offset (i : Nat) := BitVec.ofNat 64 (192 + 8 * i)
def scan (n : Nat) := clear :: (List.range n).flatMap foldLimb
def position (pc : Val) : Nat → Val
  | 0 => pc+2#64
  | i+1 => position pc i + 10#64

structure Scanned (s t : Cpu) (acc pc : Val) : Prop where
  rip : t.rip = pc
  sp : t.regs.get .rsp = s.regs.get .rsp
  mem : t.mem = s.mem
  live : t.ms = none
  dst : t.regs.get .rbx = s.regs.get .rbx
  flag : t.regs.get .r13 = s.regs.get .r13
  value : t.regs.get .rax = acc

def readLimb (i : Nat) := loadWord .rcx .rbx (offset i) 7
def mergeLimb : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩

theorem limb_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    Scanned s (execute (foldLimb i) s)
      (s.regs.get .rax ||| (byteView s.mem).read64 (s.regs.get .rbx + offset i)) (s.rip+10#64) := by
  change Scanned _ (step mergeLimb (step (readLimb i) s)) _ _
  have h := step_or_reg_op (s := step (readLimb i) s) (len := 3) .q .rax false
    (.reg .rcx) (by rw [readLimb,load_word_effect _ _ _ _ _ live]; exact live) rfl
  rw [mergeLimb,h,readLimb,load_word_effect _ _ _ _ _ live]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,live,
    Cpu.readOperand,Cpu.getReg,Value.trunc_q,Value.writeView_q,BitVec.add_assoc,byteView_read64]

def limbTrace (pc ptr : Val) (i : Nat) : Trace :=
  [(pc,readLimb i,[⟨false,ptr+offset i,8⟩]),(pc+7#64,mergeLimb,[])]
def scanEvents (pc ptr : Val) : Nat → Trace
  | 0 => [(pc,clear,[])]
  | i+1 => scanEvents pc ptr i ++ limbTrace (position pc i) ptr i

theorem load_events (s : Cpu) (i : Nat) :
    Crypto.Poly1305.X86_64.localAccesses s (readLimb i) =
    some [⟨false,s.regs.get .rbx+offset i,8⟩] := by
  simp [readLimb,loadWord,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Size.bytes,fromReg,Ea.addr,Ea.offset,BitVec.add_comm]

theorem scan_effect (s : Cpu) (n : Nat) (live : s.ms = none) :
    Scanned s (execute (scan n) s) (accum (byteView s.mem) (s.regs.get .rbx) n) (position s.rip n) ∧
    parentTrace (scan n) s = scanEvents s.rip (s.regs.get .rbx) n := by
  induction n with
  | zero =>
    refine ⟨?_,rfl⟩
    change Scanned _ (step clear s) _ _
    rw [clear,clear_register _ _ live]
    constructor <;> simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,live,accum,position]
  | succ n ih =>
    obtain ⟨x,tr⟩ := ih
    have w := limb_effect _ n x.live
    have more : scan (n+1) = scan n ++ foldLimb n := by simp [scan,List.range_succ]
    rw [more,execute_append,parent_trace_append,tr,scanEvents]
    refine ⟨⟨by rw [w.rip,x.rip];rfl,w.sp.trans x.sp,w.mem.trans x.mem,w.live,w.dst.trans x.dst,
      w.flag.trans x.flag,?_⟩,?_⟩
    · rw [w.value,x.value,x.mem,x.dst];rfl
    · rw [show foldLimb n = [readLimb n,mergeLimb] from rfl]
      simp only [parentTrace,observes_eq,load_events]
      rw [readLimb,load_word_effect _ _ _ _ _ x.live,x.dst,x.rip]
      rfl

theorem Cursor.dst (x : Cursor c 3 s e) : s.regs.get .rbx = loc c.cpu .result :=
  congrFun x.bankEq .result

theorem Cursor.scan_data (x : Cursor c 3 s e) (m : Nat) (ok : m ≤ 12) :
    DataGrants c.clip (scan m) s := by
  induction m with
  | zero => exact ⟨⟨[],rfl,by simp⟩,trivial⟩
  | succ m ih =>
    rw [show scan (m+1) = scan m ++ foldLimb m by simp [scan,List.range_succ],data_grants_append]
    refine ⟨ih (by omega),⟨_,load_events _ m,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
    intro access hit p byte
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨j,hj,rfl⟩ := byte
    change j < 8 at hj
    have rd := (scan_effect s m x.live).1
    simp only [rd.dst,x.dst,offset,BitVec.add_assoc,← BitVec.ofNat_add]
    have p := caller_region_contains_offset _ (c.layout.valid .result)
      (192 + 8 * m + j) (by change _ < 288;omega)
    exact ⟨(c.reads .result _ p).1,(c.reads .result _ p).2,c.held .result _ p⟩

#print axioms Cursor.scan_data
end Crypto.BlsG2InSubgroup.X86_64
