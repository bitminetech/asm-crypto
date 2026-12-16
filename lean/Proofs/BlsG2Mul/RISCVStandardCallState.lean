import Proofs.BlsG2Mul.RISCVStandardDoubleResources
import Proofs.BlsG2Mul.RISCVStandardCallEntryExact
import Proofs.BlsG2Mul.RISCVStandardFinalEntryExact
import Proofs.BlsG2Mul.RISCVStandardFinalSaved
import Proofs.BlsG2Mul.RISCVStandardCallSaved
import Proofs.BlsG2Mul.RISCVStandardCallPublic
import Proofs.BlsG2Mul.RISCVStandardReturnFacts

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

inductive Child where | double | add | finish deriving DecidableEq

namespace Child

def argumentOffset : Child → Nat | .double => 100 | .add => 204 | .finish => 220
def callOffset : Child → Nat | .double => 104 | .add => 210 | .finish => 226
def entered : Child → CPU → CPU | .double => doubleEntry | .add => addEntry | .finish => finalEntry
def args : Child → List Crypto.X25519.Invert.RISCV64.Op | .double => doubleSetup | .add => addArgs | .finish => finalArgs
def delta : Child → Int | .double => BlsG2MulProfileImage.riscvDoubleDelta | _ => BlsG2MulProfileImage.riscvAddDelta
def events (k : Child) (s : CPU) : Trace :=
  observations k.args s ++ observations [linkedCall k.delta k.callOffset] (execute k.args s)

theorem saved (k : Child) (s : CPU) :
    (k.entered s).reg 9 = s.reg 9 ∧ (k.entered s).reg 18 = s.reg 18 ∧
    (k.entered s).reg 19 = s.reg 19 ∧ (k.entered s).reg 20 = s.reg 20 ∧
    (k.entered s).reg 21 = s.reg 21 := by
  cases k
  · exact double_entry_saved s
  · exact add_entry_saved s
  · exact final_entry_saved s
end Child

structure Active {base : Addr} (c : Invocation base) (s : CPU) extends Current c s where
  sp : s.reg 2 = work c.cpu
  res : s.reg 9 = output c.cpu
  key : s.reg 18 = scalarPtr c.cpu
  src : s.reg 20 = point c.cpu
  inf : s.reg 21 = (infinityRegion c.cpu).base
  slots : ∀ p, (saved c.cpu).Contains p → s.mem.cells p =
    (writeWords c.cpu.mem (c.cpu.reg 2-112#64) (fun i => c.cpu.reg (frameSlot i).register) 13).cells p

variable {base : Addr} {c : Invocation base} {s t : CPU}

structure Prepared (k : Child) (entry s u : CPU) : Prop where
  pc : u.pc = if k = .double then doubleBase entry.pc else addBase entry.pc
  link : u.reg 1 = entry.pc + BitVec.ofNat 64 (k.callOffset+4)
  stack : u.reg 2 = s.reg 2
  first : u.reg 10 = if k = .add then s.reg 9 else s.reg 2
  second : u.reg 11 = if k = .double then s.reg 9 else if k = .add then s.reg 2 + 288#64 else s.reg 21
  result : k ≠ .double → u.reg 12 = if k = .add then s.reg 2 else s.reg 9
  memory : u.mem = s.mem

theorem Active.prepare (h : Active c s) (k : Child)
    (pc : s.pc = c.cpu.pc + BitVec.ofNat 64 k.argumentOffset) :
    Replay (imagesAt c.cpu) s (k.events s) (k.entered s) ∧ Prepared k c.cpu s (k.entered s) := by
  cases k
  · obtain ⟨p,a,b,d,e,f,g⟩ := double_entry_exact _ _ h.placed.main_code h.placed.grants pc
    exact ⟨p,a,b,d,e,f,fun no => False.elim (no rfl),g⟩
  · obtain ⟨p,a,b,d,e,f,g,i⟩ := add_entry_exact _ _ h.placed.main_code h.placed.grants pc
    exact ⟨p,a,b,d,e,f,fun _ => g,i⟩
  · obtain ⟨p,a,b,d,e,f,g,i⟩ := final_entry_exact _ _ h.placed.main_code h.placed.grants pc
    exact ⟨p,a,b,d,e,f,fun _ => g,i⟩

theorem Active.enter (h : Active c s) (k : Child)
    (pc : s.pc = c.cpu.pc + BitVec.ofNat 64 k.argumentOffset) :
    Replay (linkedAt c.cpu) s (k.events s) (k.entered s) ∧ Prepared k c.cpu s (k.entered s) ∧
    Nested c (k.entered s) := by
  obtain ⟨localRun,a⟩ := h.prepare k pc
  have run := embed_main localRun
  refine ⟨run,a,h.toCurrent.advance run (fun p _ => by rw [a.memory]),a.stack.trans h.sp,?_⟩
  have even : c.cpu.pc.toNat % 2 = 0 := c.placed.even .main
  rw [a.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,even]
  cases k <;> decide

structure Called (c : Invocation base) (k : Child) (dst : Slot) (s t : CPU) : Prop where
  active : Active c t
  pc : t.pc = c.cpu.pc+BitVec.ofNat 64 (k.callOffset+4)
  counter : t.reg 19 = s.reg 19
  exterior : ∀ p, ¬(childStack c.cpu).Contains p → ¬(dst.region c.cpu).Contains p →
    t.mem.cells p = s.mem.cells p

theorem Active.resume (h : Active c s) {k : Child} (dst : Slot)
    (prep : Prepared k c.cpu s (k.entered s)) (resumed : Resumed (k.entered s) t)
    {ev : Trace} (path : Replay (linkedAt c.cpu) s ev t)
    (frame : ∀ p, ¬(childStack c.cpu).Contains p → ¬(dst.region c.cpu).Contains p →
      t.mem.cells p = (k.entered s).mem.cells p) : Called c k dst s t := by
  have exterior (p : Addr) (a : ¬(childStack c.cpu).Contains p) (b : ¬(dst.region c.cpu).Contains p) :
      t.mem.cells p = s.mem.cells p := (frame p a b).trans (by rw [prep.memory])
  have stable := h.toCurrent.advance path (fun p ha =>
    exterior p (fun hit => ha (.inr (c.childStack_inside p hit))) (fun hit => ha (c.slot_exclusive dst p hit)))
  obtain ⟨out,key,index,src,inf⟩ := k.saved s
  exact ⟨⟨stable,resumed.sp.trans (prep.stack.trans h.sp),(resumed.saved 2).trans (out.trans h.res),
    (resumed.saved 3).trans (key.trans h.key),(resumed.saved 5).trans (src.trans h.src),
    (resumed.saved 6).trans (inf.trans h.inf),
    fun p hit => (exterior p (fun u => c.childStack_saved p ⟨u,hit⟩)
      (fun u => c.slot_saved dst p ⟨u,hit⟩)).trans (h.slots p hit)⟩,
    resumed.pc.trans prep.link,(resumed.saved 4).trans index,exterior⟩

#print axioms Active.enter
#print axioms Active.resume
end Crypto.BlsG2Mul.Standard.RISCV64
