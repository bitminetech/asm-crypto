import Proofs.BlsSkToPk.ARMMulCode

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Mul.ARM64.Standard (EntryMemory EntryCode outerStack entryOutput SamePublic generic_path
  inputPoint scalarValue functional_trace_ethlib stepsBound AmbientCall)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

structure Multiplied (s x : State) : Prop where
  pc : x.pc = s.pc+168#64
  stack : x.sp = (layoutAt s).low
  live : x.status = .Running
  output : x.readReg64 .x20 = s.readReg64 .x1
  value : pointValue x.mem ((layoutAt s).low+176#64) = coordinates (product (key s))
  frame : ∀ p, ¬(layoutAt s).callee.Contains p → ¬(layoutAt s).result.Contains p →
    x.mem.cells p = (mulEntry s.pc s).mem.cells p

variable {base : Address} {s t x y : State}

theorem multiplied (r : Resources base s) (h : AtMul base s (mulEntry base s))
    (res : pointValue x.mem ((mulEntry base s).readReg64 .x2) =
      coordinates (Crypto.BlsG1Mul.reference (scalarValue (mulEntry base s)) (inputPoint (mulEntry base s))))
    (ret : Crypto.BlsG1Double.ARM64.ReturnFacts (mulEntry base s) x)
    (frame : ∀ p, ¬(outerStack (mulEntry base s)).Contains p → ¬(entryOutput (mulEntry base s)).Contains p →
      x.mem.cells p = (mulEntry base s).mem.cells p) : Multiplied s x := by
  have stack : outerStack (mulEntry base s) = (layoutAt s).callee := by
    rw [outerStack,h.stack,Stack.callee_eq]; rfl
  have result : entryOutput (mulEntry base s) = (layoutAt s).result := by
    rw [entryOutput,h.result,Stack.result_eq]; rfl
  rw [h.result,h.inputs.1,h.inputs.2] at res
  rw [stack,result] at frame
  refine ⟨by rw [r.pc]; exact ret.returns.trans h.link,ret.stack.trans h.stack,ret.live,?_,res,?_⟩
  · have out : x.readReg64 .x20 = (mulEntry base s).readReg64 .x20 := ret.saved 3
    exact out.trans h.output
  · rw [r.pc];exact frame

theorem before_public (base : Address) (stack : s.sp = t.sp)
    (input : s.readReg64 .x0 = t.readReg64 .x0) (ok : accepted (key s) = accepted (key t)) :
    mulTrace base s = mulTrace base t := by
  have low : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,stack]
  simp only [mulTrace,decisionTrace,parseTrace,low,stack,input,ok]

theorem multiply_pair (a : Resources base s) (b : Resources base t)
    (stack : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (ok : accepted (key s) = true) (ok' : accepted (key t) = true) :
    ∃ x y e, e.length = (mulTrace base s).length + stepsBound ∧
      LinkedExecution (imageAt base) s e x ∧ LinkedExecution (imageAt base) t e y ∧
      Multiplied s x ∧ Multiplied t y ∧
      Crypto.AES128CTR.ARM64.RegisterFrame BlsG1Double.ARM64.protectedRegister (mulEntry base s) x ∧
      Crypto.AES128CTR.ARM64.RegisterFrame BlsG1Double.ARM64.protectedRegister (mulEntry base t) y := by
  obtain ⟨left,h⟩ := mul_launch a ok
  obtain ⟨right,k⟩ := mul_launch b ok'
  let c := mulCaller a h left
  let d := mulCaller b k right
  have low : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,stack]
  have same : SamePublic (mulEntry base s) (mulEntry base t) :=
    ⟨by rw [h.stack,k.stack,low],by rw [h.result,k.result,low],by rw [h.point,k.point,low],
      by rw [h.scalar,k.scalar,low],by rw [h.link,k.link]⟩
  obtain ⟨u,v,e,p,q,bound,uv,vv,_,_,ru,rv,_,_,fu,fv⟩ := functional_trace_ethlib same
    h.pc k.pc c.loaded d.loaded h.live k.live c.aligned d.aligned c.memory d.memory c.code d.code
    c.canonical d.canonical c.curve d.curve
  rw [← before_public base stack input (ok.trans ok'.symm)] at right
  exact ⟨u,v,_,by rw [List.length_append,bound],left.append (embed_multiply (generic_path p)),
    right.append (embed_multiply (generic_path q)),multiplied a h uv ru fu,multiplied b k vv rv fv,
    BlsG1Mul.ARM64.Standard.family_platform p,BlsG1Mul.ARM64.Standard.family_platform q⟩

end Crypto.BlsSkToPk.ARM64
