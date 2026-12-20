import Proofs.KzgBatchImages.X86Lengths

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Range
open Crypto.Keccak256 (byteLength)
open Crypto.KzgRecoverCellsAndKzgProofs.Image
open Crypto.Kzg.BatchResult (required)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)

def low : List Instr := [⟨.bin .cmp .q (.reg .rax) (.imm 64),4⟩, ⟨.jcc .b 1302,6⟩]
def high : List Instr := [⟨.bin .cmp .q (.reg .rax) (.imm 128),6⟩, ⟨.jcc .a 1310,6⟩]
def status (lo : Bool) : Instr := ⟨.mov .d (.reg .rax) (.imm (if lo then 19 else 20)),5⟩

def count (s : Cpu) := (s.regs.get .rax).toNat

private theorem cmp (s : Cpu) (bound : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm bound),n⟩ s =
      {s with flags := Flags.sub .q (s.regs.get .rax) bound s.flags, rip := s.rip + BitVec.ofNat 64 n} := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip]

private theorem above (a b : Val) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Flags.fromResult,
    Flags.subResult, Value.isZero, ← BitVec.toNat_inj]
  omega

theorem low_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 1312) = true) :
    let t := execute low s
    t.rip = s.rip + (if count s < 64 then 1312#64 else 10#64) ∧
    count t = count s ∧ t.mem = s.mem ∧ t.ms = none := by
  simp only [low,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp _ _ _ live,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp [Value.uval,Value.trunc_q,count,BitVec.add_assoc,live]
  split <;> rfl

theorem high_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 1322) = true) :
    let t := execute high s
    t.rip = s.rip + (if 128 < count s then 1322#64 else 12#64) ∧ t.mem = s.mem ∧ t.ms = none := by
  simp only [high,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp _ _ _ live,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp [above,count,BitVec.add_assoc,live]
  split <;> rfl

def emit (s : Cpu) (lo : Bool) := step (status lo) s

theorem emitted (s : Cpu) (lo : Bool) (live : s.ms = none) :
    (emit s lo).regs.get .rax = (if lo then 19 else 20) ∧ (emit s lo).mem = s.mem := by
  rw [emit,status,step_mov_reg_imm .d .rax _ (show Live _ from live)]
  cases lo <;> exact ⟨rfl,rfl⟩

def layout (code : List (Array UInt8)) : Prop :=
  byteLength (code.take 23) = 82 ∧ byteLength (code.take 25) = 92 ∧
  ((code.drop 23).take 4).mapM decodeChunk = some (low ++ high) ∧
  byteLength (code.take 303) = 1394 ∧ byteLength (code.take 312) = 1414 ∧
  ((code.drop 303).take 1).mapM decodeChunk = some [status true] ∧
  ((code.drop 312).take 1).mapM decodeChunk = some [status false]

theorem linked : layout x86Instructions ∧ layout x86ADXInstructions := by
  unfold layout
  decide +kernel

/-- The second comparison executes only on the fall-through edge. -/
def run (s : Cpu) :=
  let t := execute low s
  if t.rip = s.rip + 10#64 then execute high t else t

theorem run_effect (s : Cpu) (base : BitVec 64) (start : s.rip = base + 82#64)
    (live : s.ms = none)
    (below : canonical (base + 1394#64) = true)
    (above : canonical (base + 1414#64) = true) :
    let t := run s
    t.rip = base + (if count s < 64 then 1394#64 else if 128 < count s then 1414#64 else 104#64) ∧
    t.mem = s.mem ∧ t.ms = none := by
  let u := execute low s
  obtain ⟨pc,n,mem,ok⟩ := low_effect s live (by rw [start, BitVec.add_assoc]; exact below)
  change u.rip = _ at pc
  change (if u.rip = s.rip + 10#64 then execute high u else u).rip = _ ∧ _
  by_cases small : count s < 64
  · rw [if_pos small] at pc
    have jump : u.rip ≠ s.rip + 10#64 := by rw [pc]; bv_omega
    simp only [run, show execute low s = u by rfl, if_neg jump, if_pos small]
    rw [pc, start, BitVec.add_assoc]
    exact ⟨rfl,mem,ok⟩
  · rw [if_neg small] at pc
    obtain ⟨pc',mem',ok'⟩ := high_effect u ok (by rw [pc, start, BitVec.add_assoc, BitVec.add_assoc]; exact above)
    simp only [run, show execute low s = u by rfl, if_pos pc, if_neg small]
    rw [pc', pc, start, n, BitVec.add_assoc, BitVec.add_assoc]
    refine ⟨?_,mem'.trans mem,ok'⟩
    split <;> rfl

theorem rejected (s : Cpu) (base : BitVec 64) (start : s.rip = base + 82#64)
    (live : s.ms = none)
    (below : canonical (base + 1394#64) = true)
    (above : canonical (base + 1414#64) = true)
    (v : Input) (space : required 0 ≤ v.capacity)
    (same : v.cells.size = v.indices.length) (indices : count s = v.indices.length)
    (invalid : v.indices.length < 64 ∨ 128 < v.indices.length) :
    let t := run s
    let out := emit t (decide (t.rip = base + 1394#64))
    (t.rip = base + 1394#64 ∨ t.rip = base + 1414#64) ∧
    reference v = (out.regs.get .rax, none) ∧ out.mem = s.mem := by
  obtain ⟨pc,mem,ok⟩ := run_effect s base start live below above
  rw [indices] at pc
  have distinct : base + 1414#64 ≠ base + 1394#64 := by bv_omega
  obtain ⟨rc,untouched⟩ := emitted (run s) (decide ((run s).rip = base + 1394#64)) ok
  dsimp only
  rw [untouched,rc,pc,count_error v space same invalid]
  by_cases short : v.indices.length < 64
  · simp [short,mem]
  · simp [short,invalid.resolve_left short,distinct,mem]

#print axioms run_effect
#print axioms rejected
#print axioms linked
#print axioms low_effect
#print axioms high_effect
#print axioms emitted
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Range
