import Proofs.BlsClearCofactor.X86ArithmeticWalk
import Proofs.BlsClearCofactor.Effects
import Proofs.BlsPsi.X86Equal
import Proofs.BlsPsi.X86ADXEqual
import Proofs.BlsPsi2.X86Equal
import Proofs.BlsPsi2.X86ADXEqual

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsClearCofactor.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsClearCofactorImage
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

def usage : Callee → Nat
  | .signed => 3160
  | .add => 2456
  | .double => 856
  | .psi => 1864
  | .psi2 => 1768
  | .neg => 128

def child (s : Cpu) (k : Callee) := stackRegion (s.regs.get .rsp) (usage k)

def bound : Callee → Nat
  | .signed => BlsG2MulNegX.X86_64.stepsBound
  | .add => BlsG2Add.X86_64.traceBound
  | .double => BlsG2Double.X86_64.traceBound
  | .psi => if hasADX then BlsPsi.X86_64.ADX.instructionBound else BlsPsi.X86_64.instructionBound
  | .psi2 => if hasADX then BlsPsi2.X86_64.ADX.instructionBound else BlsPsi2.X86_64.instructionBound
  | .neg => 217

def link (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp)

structure Outcome (base : Val) (auth : Authority) (wide : BorrowScope)
    (k : Callee) (s t : Cpu) (e : Trace) : Prop where
  path : Walk base auth wide s e t
  pc : t.rip = link s
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : Value (byteView s.mem) (byteView t.mem) (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) k
  frame : ∀ p, ¬(child s k).Contains p →
    ¬Writes (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) p k →
    t.mem.read p = s.mem.read p

structure Public (k : Callee) (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  linkEq : link s = link t
  x : s.regs.get .rdi = t.regs.get .rdi
  y : k ≠ .psi2 → s.regs.get .rsi = t.regs.get .rsi
  z : k = .signed ∨ k = .add → s.regs.get .rdx = t.regs.get .rdx

def Args (l : Locations) (s : Cpu) (o : Op) :=
  Arguments l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) o

theorem public_args {l : Locations} {o : Op}
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (eq : link s = link t)
    (x : Args l s o) (y : Args l t o) : Public o.callee s t := by
  cases o <;> simp only [Args,Arguments,Op.callee] at x y ⊢
  all_goals
    refine ⟨pc,stack,eq,?_,?_,?_⟩
    all_goals simp_all

theorem Outcome.bankEq (h : Outcome base a wide k s t e) : bank t = bank s := by
  have x : t.regs.get .rbp = s.regs.get .rbp := h.saved 1
  have y : t.regs.get .r12 = s.regs.get .r12 := h.saved 2
  have z : t.regs.get .rbx = s.regs.get .rbx := h.saved 0
  simp only [bank,x,y,z]

theorem Outcome.progress {n : Site} {l : Locations} {p : EthLib.Cryptography.Bls.G2}
    (h : Outcome base a wide (op n).callee s t e)
    (args : Args l s (op n)) (tr : Tracks l p n.val (byteView s.mem))
    (valid : ∀ i, (pointRegion (l i)).Valid)
    (apart : ∀ i j, i ≠ j → (pointRegion (l i)).Disjoint (pointRegion (l j)))
    (space : ∀ i, (pointRegion (l i)).Disjoint (child s (op n).callee)) :
    Tracks l p (n.val+1) (byteView t.mem) := by
  refine tr.advance valid (Arguments.updated args tr h.value ?_)
  intro i notWritten addr here
  refine congrArg (fun b => some (none,b)) (h.frame addr (fun hf => space i addr ⟨here,hf⟩) ?_)
  intro written
  obtain ⟨j,yes,there⟩ := Arguments.written args written
  have ne : i ≠ j := by intro bad; subst j; simp [notWritten] at yes
  exact apart i j ne addr ⟨here,there⟩

#print axioms Outcome.progress
end Crypto.BlsClearCofactor.X86_64
