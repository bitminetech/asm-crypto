import Proofs.BlsHashToG2Point.X86Install
import Proofs.BlsHashToG2Point.X86FieldRun
import Proofs.BlsHashToG2Point.X86SwuRun
import Proofs.BlsHashToG2Point.X86IsoRun
import Proofs.BlsHashToG2Point.X86AddRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]

local instance isoProfile : BlsIsoMapG2.X86_64.FeatureProfile := ⟨hasADX⟩

def fieldProfile : BlsFpFromBytes64.X86_64.Profile := if hasADX then .adx else .baseline

def placed (l : Layout) (base : BitVec 64) (auth : Authority) (s : Cpu) : Phase → Prop
  | .field0 | .field1 | .field2 | .field3 => Field.Placement l fieldProfile auth base s
  | .swu0 | .swu1 => Swu.Placement l hasADX base auth s
  | .iso0 | .iso1 => Iso.Placement l base auth s
  | .add => Add.Placement l base auth s
  | _ => False

def stageBound : Phase → Nat
  | .field0 | .field1 | .field2 | .field3 => BlsFpFromBytes64.X86_64.traceCount fieldProfile
  | .swu0 | .swu1 => BlsSimpleSwu.X86_64.pairedBound hasADX
  | .iso0 | .iso1 => BlsIsoMapG2.X86_64.instructionBound
  | .add => BlsG2Add.X86_64.traceBound
  | _ => 0

inductive Route (l : Layout) (base : BitVec 64) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  | convert {k : Fin 4} (h : Convert.Setup l k fieldProfile auth base s)
      (run : Convert.Run (Convert.caller h) e t)
  | map {k : Fin 2} (h : MapCall.Setup l k hasADX base auth s) (run : MapCall.Run h e t)
  | iso {k : Fin 2} (h : IsoCall.Setup l k base auth s) (run : IsoCall.Run h e t)
  | add (h : AddCall.Setup l base auth s) (run : AddCall.Run h e t)

structure Started (l : Layout) (base : BitVec 64) (auth : Authority) (i : Phase) (s : Cpu) : Prop where
  resources : Entry l base auth s
  install : placed l base auth s i
  operands : i.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx)
  data : i.Data l (byteView s.mem)

structure Executed (l : Layout) (base : BitVec 64) (auth : Authority) (i : Phase)
    (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  route : Route l base auth s e t
  effect : i.Effect l (byteView s.mem) (byteView t.mem) (t.regs.get .rax)

variable {l : Layout} {base : BitVec 64} {auth : Authority} {s t : Cpu} {i : Phase}

theorem Started.pair (a : Started l base auth i s) (b : Started l base auth i t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    ∃ u v e, e.length ≤ stageBound i ∧ Executed l base auth i s e u ∧
      Executed l base auth i t e v := by
  cases i
  · have x := Field.field0 a.resources a.install a.operands
    have y := Field.field0 b.resources b.install b.operands
    obtain ⟨e,u,v,bound,p,q⟩ := Convert.pair (Convert.caller x) (Convert.caller y)
      ⟨x.pc.trans y.pc.symm,sp,congrArg Region.base (x.dst.trans y.dst.symm),congrArg Region.base (x.src.trans y.src.symm),link⟩
    exact ⟨u,v,e,bound.le,⟨.convert x p,Convert.next x p a.data⟩,⟨.convert y q,Convert.next y q b.data⟩⟩
  · have x := Field.field1 a.resources a.install a.operands
    have y := Field.field1 b.resources b.install b.operands
    obtain ⟨e,u,v,bound,p,q⟩ := Convert.pair (Convert.caller x) (Convert.caller y)
      ⟨x.pc.trans y.pc.symm,sp,congrArg Region.base (x.dst.trans y.dst.symm),congrArg Region.base (x.src.trans y.src.symm),link⟩
    exact ⟨u,v,e,bound.le,⟨.convert x p,Convert.next x p a.data⟩,⟨.convert y q,Convert.next y q b.data⟩⟩
  · have x := Field.field2 a.resources a.install a.operands
    have y := Field.field2 b.resources b.install b.operands
    obtain ⟨e,u,v,bound,p,q⟩ := Convert.pair (Convert.caller x) (Convert.caller y)
      ⟨x.pc.trans y.pc.symm,sp,congrArg Region.base (x.dst.trans y.dst.symm),congrArg Region.base (x.src.trans y.src.symm),link⟩
    exact ⟨u,v,e,bound.le,⟨.convert x p,Convert.next x p a.data⟩,⟨.convert y q,Convert.next y q b.data⟩⟩
  · have x := Field.field3 a.resources a.install a.operands
    have y := Field.field3 b.resources b.install b.operands
    obtain ⟨e,u,v,bound,p,q⟩ := Convert.pair (Convert.caller x) (Convert.caller y)
      ⟨x.pc.trans y.pc.symm,sp,congrArg Region.base (x.dst.trans y.dst.symm),congrArg Region.base (x.src.trans y.src.symm),link⟩
    exact ⟨u,v,e,bound.le,⟨.convert x p,Convert.next x p a.data⟩,⟨.convert y q,Convert.next y q b.data⟩⟩
  · have x := Swu.swu0 a.resources a.install a.operands a.data.input
    have y := Swu.swu0 b.resources b.install b.operands b.data.input
    obtain ⟨u,v,e,bound,p,q⟩ := MapCall.pair x y sp link
    exact ⟨u,v,e,bound,⟨.map x p,p.result⟩,⟨.map y q,q.result⟩⟩
  · have x := Swu.swu1 a.resources a.install a.operands a.data.input
    have y := Swu.swu1 b.resources b.install b.operands b.data.input
    obtain ⟨u,v,e,bound,p,q⟩ := MapCall.pair x y sp link
    exact ⟨u,v,e,bound,⟨.map x p,p.result⟩,⟨.map y q,q.result⟩⟩
  · have x := Iso.iso0 a.resources a.install a.operands a.data.input
    have y := Iso.iso0 b.resources b.install b.operands b.data.input
    obtain ⟨u,v,e,bound,p,q⟩ := IsoCall.pair x y sp link
    exact ⟨u,v,e,bound,⟨.iso x p,p.result⟩,⟨.iso y q,q.result⟩⟩
  · have x := Iso.iso1 a.resources a.install a.operands a.data.input
    have y := Iso.iso1 b.resources b.install b.operands b.data.input
    obtain ⟨u,v,e,bound,p,q⟩ := IsoCall.pair x y sp link
    exact ⟨u,v,e,bound,⟨.iso x p,p.result⟩,⟨.iso y q,q.result⟩⟩
  · have x := Add.add a.resources a.install a.operands a.data.input
    have y := Add.add b.resources b.install b.operands b.data.input
    obtain ⟨u,v,e,bound,p,q⟩ := AddCall.pair x y sp link
    exact ⟨u,v,e,bound.le,⟨.add x p,p.result⟩,⟨.add y q,q.result⟩⟩
  · exact False.elim a.install
  · exact False.elim a.install
  · exact False.elim a.install

#print axioms Started.pair

end Crypto.BlsHashToG2Point.X86_64.Stages
