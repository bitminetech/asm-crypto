import Proofs.BlsAggregateKeys.ARMAdmission
import Proofs.BlsAggregateKeys.ARMLaunch
import Proofs.BlsAggregateKeys.ARMGate

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)
open Crypto.BlsG1Double (pointValue coordinates readPoint)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)

set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

def list (s : State) := (header s).keys s.mem

structure Public (a b : State) : Prop where
  pc : a.pc = b.pc
  stack : a.sp = b.sp
  input : listBase a = listBase b
  output : (output a).base = (output b).base
  layout : header a = header b
  keys : list a = list b
  link : a.readReg64 .lr = b.readReg64 .lr

structure Active (s t : State) : Prop where
  path : ∃ e, LinkedExecution (imageAt s.pc) s e t
  stack : t.sp = s.sp - 528#64
  live : t.status = .Running
  memory : Preserves (layoutAt s) (frameMem s 96#64) t.mem

structure Registers (s : State) (i : Nat) (t : State) : Prop where
  output : t.readReg64 .x20 = (output s).base
  key : t.readReg64 .x21 = ((header s).slot i).base
  count : t.readReg64 .x22 = (header s).remaining i

structure Ready (s : State) (i : Nat) (ks : Keys) (p : G1 Fp) (t : State) : Prop where
  active : Active s t
  pc : t.pc = s.pc + 140#64
  regs : Registers s i t
  suffix : (list s).drop i = ks
  value : pointValue t.mem (layoutAt s).low = coordinates p

structure Validating (s : State) (i : Nat) (k : BLSPubkey) (p : G1 Fp) (t : State) : Prop where
  entry : ValidationEntry s.pc s t i
  link : t.readReg64 .lr = s.pc + 152#64
  regs : Registers s i t
  bytes : inputBytes t = k
  value : pointValue t.mem (layoutAt s).low = coordinates p

structure Validated (s : State) (i : Nat) (k : BLSPubkey) (p : G1 Fp) (t : State) : Prop where
  active : Active s t
  pc : t.pc = s.pc + 152#64
  regs : Registers s i t
  status : t.readReg64 .x0 = BlsKeyValidatePoint.status k
  point : ∀ q, BlsKeyValidatePoint.reference k = some q → readPoint t.mem ((layoutAt s).low + 144#64) = q
  value : pointValue t.mem (layoutAt s).low = coordinates p

variable {s t u : State} {i : Nat} {k : BLSPubkey} {tail : Keys} {p : G1 Fp}

theorem Active.next (a : Active s t) {e} (run : LinkedExecution (imageAt s.pc) t e u)
    (sp : u.sp = t.sp) (live : u.status = .Running) (mem : u.mem = t.mem) : Active s u := by
  obtain ⟨_,h⟩ := a.path
  exact ⟨⟨_,h.append run⟩,sp.trans a.stack,live,by rw [mem];exact a.memory⟩

theorem Ready.validate (r : Ready s i (k::tail) p t) (v : Placed s)
    (code : (wrapper s.pc).CodeLoaded s.mem) :
    LinkedExecution (imageAt s.pc) t (validateTrace t) (validateEntry t) ∧
      Validating s i k p (validateEntry t) := by
  obtain ⟨_,before⟩ := r.active.path
  have path := validate_path s.pc t r.pc (before.keeps_code code) r.active.live
  obtain ⟨pc,lr,sp,src,dst,out,key,num,mem,live⟩ := validate_entry s.pc t r.pc
  have ptr := src.trans r.regs.key
  have c : Header.Cursor (header s) s.mem i k tail := ⟨r.suffix⟩
  refine ⟨path,⟨pc,live.trans r.active.live,sp.trans r.active.stack,ptr,?_,⟨_,before.append path⟩,
    by rw [mem];exact r.active.memory⟩,lr,
    ⟨out.trans r.regs.output,key.trans r.regs.key,num.trans r.regs.count⟩,?_,?_⟩
  · rw [dst,sp]
  · simp only [inputBytes,BlsG1Uncompress.ARM64.input,ptr,mem]
    exact c.read v.input ((saved_frame s v.good).input v r.active.memory)
  · rw [mem];exact r.value

theorem Validating.finish (r : Validating s i k p t) (v : Placed s) {e}
    (run : LinkedExecution (imageAt s.pc) t e u)
    (z : BlsKeyValidatePoint.ARM64.SerialResult t u) :
    Validated s i k p u := by
  obtain ⟨_,before⟩ := r.entry.prefixPath
  have changed : ∀ x, ¬(layoutAt s).callee.Contains x → ¬(layoutAt s).point.Contains x →
      u.mem.cells x = t.mem.cells x := by
    rw [← r.entry.stack_eq,← r.entry.point_eq]
    exact fun x a b => z.frame x a (.inr b)
  obtain ⟨stable,kept⟩ := Preserves.validate v.good changed
  refine ⟨⟨⟨_,before.append run⟩,z.stackRestored.trans r.entry.stack,z.live,r.entry.memory.trans stable⟩,
    z.pc.trans r.link,⟨(z.saved 3).trans r.regs.output,(z.saved 4).trans r.regs.key,
    (z.saved 5).trans r.regs.count⟩,z.status.trans (congrArg _ r.bytes),?_,kept.trans r.value⟩
  intro q h
  have a := z.output q (by rw [r.bytes];exact h)
  rw [r.entry.point_eq,Stack.point_eq] at a
  exact a

theorem validate_pair {b x : State} (same : Public s b)
    (left : Validating s i k p t) (right : Validating b i k p x)
    (vs : Placed s) (vb : Placed b)
    (ls : ValidationImage s.pc (keyView s i)) (lb : ValidationImage b.pc (keyView b i)) :
    ∃ e u y, LinkedExecution (imageAt s.pc) t e u ∧ LinkedExecution (imageAt b.pc) x e y ∧
      e.length ≤ BlsKeyValidatePoint.ARM64.instructionBound ∧
      Validated s i k p u ∧ Validated b i k p y := by
  have l := admit_validate vs ls left.entry
  have r := admit_validate vb lb right.entry
  have publicArgs : BlsKeyValidatePoint.ARM64.SamePublic t x := by
    have stack := left.entry.stack.trans ((congrArg (· - 528#64) same.stack).trans right.entry.stack.symm)
    refine ⟨stack,?_,?_,?_,left.bytes.trans right.bytes.symm⟩
    · rw [left.entry.input,right.entry.input,same.layout]
    · rw [left.entry.point,right.entry.point,stack]
    · rw [left.link,right.link,same.pc]
  rw [← same.pc] at r
  obtain ⟨u,y,e,a,d,n,f,g⟩ := BlsKeyValidatePoint.ARM64.paired_serial l r publicArgs
  rw [same.pc] at d
  exact ⟨e,u,y,embed_validate a,embed_validate d,n,left.finish vs (embed_validate a) f,
    right.finish vb (embed_validate d) g⟩

end Crypto.BlsAggregateKeys.ARM64
