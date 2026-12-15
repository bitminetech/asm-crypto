import Proofs.BlsSkToPk.ARMMultiply

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.BlsG1Uncompress.ARM64 (setupEvents)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

def compressEntry (x : State) := Child.compress.entered (runDecoded compressArgs x)
def compressTrace (base sp : Address) := setupEvents sp (base+168#64) 2 ++
  [⟨base+176#64,compressBase base,sp,sp,[]⟩]

structure AtCompress (base : Address) (s t : State) : Prop where
  pc : t.pc = compressBase base
  link : t.readReg64 .lr = base+180#64
  stack : t.sp = (layoutAt s).low
  live : t.status = .Running
  output : t.readReg64 .x1 = s.readReg64 .x1
  input : t.readReg64 .x0 = (layoutAt s).low+176#64
  value : pointValue t.mem (t.readReg64 .x0) = coordinates (product (key s))
  frame : ∀ p, ¬(layoutAt s).area.Contains p → t.mem.cells p = s.mem.cells p
  saved : ∀ p, (layoutAt s).savedArea.Contains p → t.mem.cells p = (launch base s).mem.cells p

variable {base : Address} {s x t : State}

theorem Multiplied.outside (h : Multiplied s x) (r : Resources base s) (ok : accepted (key s) = true)
    (p : Address) (away : ¬(layoutAt s).area.Contains p) : x.mem.cells p = s.mem.cells p := by
  have a := (mul_launch r ok).2
  have q := h.frame p (fun hit => away (r.good.inside 0 1952 (by change _ ≤ 2368;decide) p hit))
    (fun hit => away (r.good.inside 2128 144 (by change _ ≤ 2368;decide) p hit))
  rw [r.pc] at q
  exact q.trans (a.outside r p away)

theorem Multiplied.saved (h : Multiplied s x) (r : Resources base s) (ok : accepted (key s) = true)
    (p : Address) (hit : (layoutAt s).savedArea.Contains p) :
    x.mem.cells p = (launch base s).mem.cells p := by
  have fit : 2272+96 ≤ (layoutAt s).bytes := by change 2272+96 ≤ 2368;decide
  have a := (mul_launch r ok).2
  have q := h.frame p (fun x => r.good.separate 0 1952 _ _ (by decide) fit p ⟨x,hit⟩)
    (fun x => r.good.separate 2128 144 _ _ (by decide) fit p ⟨x,hit⟩)
  rw [r.pc] at q
  exact q.trans (a.memory.frame p (fun x => r.good.separate 1952 320 _ _ (by decide) fit p ⟨x,hit⟩))

theorem to_compress (r : Resources base s) (h : Multiplied s x) (ok : accepted (key s) = true)
    (code : (wrapper base).CodeLoaded x.mem) :
    LinkedExecution (imageAt base) x (compressTrace base (layoutAt s).low) (compressEntry x) ∧
    AtCompress base s (compressEntry x) := by
  have pc := h.pc
  rw [r.pc] at pc
  obtain ⟨point,out,mem,sp,pos,l⟩ := compressArgs_effect x
  have first := segment fragments.2.2.2.2.2.2.2.2.2.1 pc code (l.trans h.live)
  rw [compressArgs_events,pc,h.stack] at first
  have atCall : (runDecoded compressArgs x).pc = base+BitVec.ofNat 64 Child.compress.site := by
    rw [pos,pc,BitVec.add_assoc];rfl
  have last := Child.compress.replay atCall (first.keeps_code code) (l.trans h.live)
  rw [Child.events_eq _ base _ atCall,sp,h.stack] at last
  obtain ⟨entry,link,stack,src,dst,_,_,m,live⟩ := Child.compress.effect base _ atCall
  have ptr := (src.trans point).trans (congrArg (· + 176#64) h.stack)
  have eq := m.trans mem
  refine ⟨first.append last,entry,link,stack.trans (sp.trans h.stack),live.trans (l.trans h.live),
    dst.trans (out.trans h.output),ptr,?_,?_,?_⟩
  · rw [compressEntry,ptr,eq];exact h.value
  · rw [compressEntry,eq];exact h.outside r ok
  · rw [compressEntry,eq];exact h.saved r ok

end Crypto.BlsSkToPk.ARM64
