import Proofs.KzgComputeKzgProof.X86History
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open EthLib.Cryptography.Kzg (TrustedSetup KZGProof)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.X86_64 (savedReg Event)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)

variable {profile : Profile} {base : Val} {s u v out : Cpu} {size k off : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Trace}

def delivered (s u : Cpu) (size : Nat) : KZGProof × Vector UInt8 32 :=
  (⟨(readWords (Crypto.X86_64.byteView u.mem) (buffers s size).output.base).bytes⟩,Crypto.ChaCha20.readBytes (Crypto.X86_64.byteView u.mem) (buffers s size).answer.base 32)

theorem Preserved.delivered_eq (h : Preserved c u v) :
    delivered s v size = delivered s u size := by
  have same : readWords (Crypto.X86_64.byteView v.mem) (buffers s size).output.base =
      readWords (Crypto.X86_64.byteView u.mem) (buffers s size).output.base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ c.mapping.output
    exact fun p hp => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (h.output p (.inl hp))
  have y : Crypto.ChaCha20.readBytes (Crypto.X86_64.byteView v.mem) (buffers s size).answer.base 32 =
      Crypto.ChaCha20.readBytes (Crypto.X86_64.byteView u.mem) (buffers s size).answer.base 32 := by
    rw [← ExtendedCells.serialized,← ExtendedCells.serialized]
    apply congrArg
    exact BatchInverse.scalar_same (a := (buffers s size).answer) c.mapping.answer rfl
      (fun p hp => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (h.output p (.inr hp)))
  unfold delivered
  rw [same,y]

def answer (u : Cpu) (s : Cpu) (size : Nat) :=
  (u.regs.get .rax,if u.regs.get .rax = 0 then some (delivered s u size) else none)

structure Value (c : Invocation rom profile base s size) (st : TrustedSetup) (u : Cpu) : Prop where
  exactResult : reference size st (source s) (inputZ s) = answer u s size
  failure : u.regs.get .rax ≠ 0 → OutputSame c u

theorem Value.after (v₀ : Value c st u) (same : Preserved c u v) (status : v.regs.get .rax = u.regs.get .rax) :
    Value c st v := by
  constructor
  · rw [v₀.exactResult,answer,answer,status,same.delivered_eq]
  · intro bad
    exact same.same (v₀.failure (status ▸ bad))

theorem Value.space (v₀ : Value c st u) (fit : required ≤ size) : u.regs.get .rax ≠ 1 := by
  have fst : (reference size st (source s) (inputZ s)).1 = u.regs.get .rax := congrArg Prod.fst v₀.exactResult
  rw [← fst,reference,if_neg (Nat.not_lt.mpr fit)]
  split <;> dsimp only <;> decide

structure Result (c : Invocation rom profile base s size) (st : TrustedSetup) (out : Cpu) : Prop extends Value c st out where
  sufficient : required ≤ size → out.regs.get .rax ≠ 1
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : abiPlatform out = abiPlatform s
  unchanged : ∀ p, (scope rom profile base s size).protected p → ¬(scope rom profile base s size).exclusive p → out.mem.read p = s.mem.read p

private theorem observation_length (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, Crypto.HMACSHA256.X86_64.rangeEvents, List.length_cons, ih]


structure Restoring (c : Invocation rom profile base s size) (st : TrustedSetup) (u : Cpu) (off : Nat) : Prop where
  intact : Intact c u
  resume : Resume s s u
  pc : u.rip = base + BitVec.ofNat 64 off
  site : off = 179 ∨ off = 199
  value : Value c st u

def Execution (c : Invocation rom profile base s size) (env : Environment c) (events : Trace) (out : Cpu) :=
  ∃ es f u, events = es ++ f ∧ History c env es u ∧
    Crypto.X86_64.Linked.LinkedSchedule (family profile base) c.authority env es.length u f out

structure Done (c : Invocation rom profile base s size) (st : TrustedSetup) (env : Environment c) (k : Nat)
    (events : Trace) (out : Cpu) : Prop where
  path : Execution c env events out
  allowed : Allowed rom profile base s size events
  bound : events.length ≤ k
  result : Result c st out

theorem Done.weaken {j : Nat} (r : Done c st env k es out) (larger : k ≤ j) :
    Done c st env j es out := ⟨r.path,r.allowed,Nat.le_trans r.bound larger,r.result⟩

theorem Restoring.complete (p : Checked c env k es u)
    (h : Restoring c st u off)
    (r : FinishRun (reversed := u) c env es.length f out) :
    Done c st env (k + 16) (es ++ f) out := by
  have eq (p : Address) (hit : (scope rom profile base s size).protected p) :
      out.mem.read p = u.mem.read p := r.cells p hit
  have value := h.value.after (Preserved.of_cells c eq) r.status
  have unchanged (p : Address) (hit : (scope rom profile base s size).protected p)
      (away : ¬(scope rom profile base s size).exclusive p) : out.mem.read p = s.mem.read p :=
    (eq p hit).trans (h.intact.shared p (hit.resolve_right away))
  have result : Result c st out := by
    have edge : Step (c := c) env es.length u f out := ⟨r.ran,r.accesses⟩
    exact ⟨value,value.space,r.link,r.stack,r.live,r.saved,edge.platform.trans h.resume.platform,unchanged⟩
  have final : f.length ≤ 16 := by rw [r.nativeTrace,observation_length];decide +kernel
  refine ⟨⟨es,f,u,rfl,p.path,r.ran⟩,?_,?_,result⟩
  · exact fun e hit => (List.mem_append.mp hit).elim (p.allowed e) (r.accesses e)
  · rw [List.length_append]
    exact Nat.add_le_add p.bound final

theorem Restoring.exit (p : Checked c env k es u) (h : Restoring c st u off) :
    ∃ events out, Done c st env (k + 16) events out := by
  obtain ⟨f,out,run⟩ :=
    h.intact.finish c env es.length h.resume h.site h.pc
  exact ⟨_,_,h.complete p run⟩

#print axioms Restoring.exit

end Crypto.Kzg.ComputeKzgProof.X86_64
