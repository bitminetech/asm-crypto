import Proofs.Secp256k1Decompress.X86LiftRun

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)

def gateCode : List Instr := [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 150#64,6⟩]

structure Branch (s t : Cpu) : Prop where
  pc : t.rip = s.rip + if s.regs.get .rax = 0#64 then 9#64 else 159#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem
  live : t.ms = none

def peerTested (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem peer_test (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = peerTested s := by
  simp [peerTested, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,Value.trunc]
  congr 1
  bv_kernel

theorem branch (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 159#64) = true) :
    Branch s (execute gateCode s) := by
  have pc : (peerTested s).rip + 6#64 + 150#64 = s.rip + 159#64 := by
    simp only [peerTested,BitVec.add_assoc]; rfl
  simp only [gateCode,execute,List.foldl_cons,List.foldl_nil,peer_test _ live]
  rw [step_jcc _ _ (show (peerTested s).ms = none from live) (by intro _; rwa [pc])]
  have condition : Cc.ne.eval (peerTested s).flags = !(s.regs.get .rax == 0#64) := by
    simp [peerTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
    bv_kernel
  rw [condition]
  refine ⟨?_,rfl,rfl,live⟩
  change (if !(s.regs.get .rax == 0#64) then (peerTested s).rip + 6#64 + 150#64
    else (peerTested s).rip + 6#64) = _
  rw [pc]
  by_cases h : s.regs.get .rax = 0#64 <;> simp [h,peerTested,BitVec.add_assoc]


def tested (t : Cpu) := execute gateCode t
def gateTrace (t : Cpu) := parentTrace gateCode t

structure Tested (base : BitVec 64) (s u : Cpu) : Prop where
  pc : u.rip = base + (if u.regs.get .rax = 0#64 then 43#64 else 193#64)
  stack : u.regs.get .rsp = (localsArea s).base
  destination : u.regs.get .rbp = (outputBuffer s).base
  frame : sameOutside s u
  saved : savedIntact s u
  value : liftValue s u
  live : u.ms = none

attribute [local irreducible] liftValue decodedValue LiftX.lift

theorem Invocation.test_lift {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {tr}
    (path : LinkedReplay (family base) a s tr u) (r : AfterLift base s u) :
    LinkedReplay (family base) a u (gateTrace u) (tested u) ∧ Tested base s (tested u) := by
  have target : canonical (u.rip + 159#64) = true := by
    rw [r.pc,BitVec.add_assoc]
    exact ((c.access .main).code 193 (by change 193 < Crypto.Keccak256.byteLength DecompressImage.X86_64.instructions; decide +kernel)).1
  have d : Branch u (tested u) := branch u r.live target
  have grants : Crypto.Poly1305.X86_64.DataGrants a gateCode u :=
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  refine ⟨c.block path (ops := gateCode) (off := 34) (by decide +kernel) (by decide +kernel) r.pc grants d.live,?_⟩
  have reg : ∀ i, (tested u).regs.get i = u.regs.get i := by
    intro i
    rw [d.regs]
  refine ⟨?_,(reg _).trans r.stack,(reg _).trans r.destination,?_,?_,?_,d.live⟩
  · rw [d.pc,r.pc,reg,BitVec.add_assoc]
    split <;> rfl
  · unfold sameOutside; rw [d.mem]; exact r.frame
  · unfold savedIntact; rw [d.mem]; exact r.spills
  · simp only [liftValue,reg,d.mem]
    simpa only [liftValue] using r.value

theorem Tested.reject {base : BitVec 64} {s t : Cpu} (r : Tested base s t)
    (bad : LiftX.lift (inputBytes s) = none) : t.regs.get .rax = 5#64 ∧ t.rip = base + 193#64 := by
  have code := r.value
  simp only [liftValue,bad,decodedValue] at code
  exact ⟨code,by rw [r.pc,code,if_neg (by decide)]⟩

theorem Tested.accept {base : BitVec 64} {s t : Cpu} (r : Tested base s t)
    {q : PointMul.Point} (ok : LiftX.lift (inputBytes s) = some q) :
    t.rip = base + 43#64 ∧ PointView (byteView t.mem) (projective s).base q := by
  have code := r.value
  simp only [liftValue,ok,decodedValue] at code
  exact ⟨by rw [r.pc,code.1,if_pos rfl],code.2⟩

end Crypto.Secp256k1.Decompress.X86_64
