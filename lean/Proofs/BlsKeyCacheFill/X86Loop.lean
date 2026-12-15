import Proofs.BlsKeyCacheFill.X86Resources
import Proofs.BlsKeyCacheFill.X86EntryTrace
import Proofs.BlsKeyCacheFill.X86Events
import Proofs.BlsKeyCacheFill.X86StoreTrace

namespace Crypto.BlsKeyCacheFill.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_append parent_trace_length)
open Crypto.ChaCha20.X86_64 (execute)
set_option maxRecDepth 19000
set_option maxHeartbeats 2900000

variable {adx : Bool} {base : Val} {s b : Session adx base} {i : Nat} {t x u y : Cpu}

structure Loop (s : Session adx base) (i : Nat) (t : Cpu) : Prop where
  reached : Active s t
  ready : Ready base s.cpu i t

theorem Session.target (s : Session adx base) (i : Nat) (h : i < 500) :
    canonical (base + BitVec.ofNat 64 i) = true := s.addr i h

theorem Loop.make (p : Ready base s.cpu i t) (walk : ∃ e, s.path s.cpu e t) : Loop s i t :=
  ⟨⟨walk,p.stack,p.live.trans s.res.live⟩,p⟩

theorem Loop.begin (s : Session adx base) :
    s.path s.cpu (beginTrace s.cpu) (started s.cpu) ∧ Loop s (request s.cpu).first (started s.cpu) := by
  have clip := s.target 44 (by decide)
  have loop := s.target 47 (by decide)
  have run := embed_main (adx := adx) (start_path s.cpu s.res.pc s.res.live s.res.ownCode s.res.code s.entry clip loop)
  have g := stack_good s.cpu s.res.room
  have h := start_effect s.cpu g s.res.valid s.res.apart s.res.live
    (by rw [s.res.pc];exact clip) (by rw [s.res.pc];exact loop)
  have a := h.ready g s.res.valid s.res.apart
  rw [s.res.pc] at a
  exact ⟨run,Loop.make a ⟨_,run⟩⟩

theorem Loop.read (l : Loop s i t) :
    Request.read (byteView t.mem) (request s.cpu).args = request s.cpu := l.ready.cursor.read_eq s.res.valid

theorem Loop.lookup (l : Loop s i t) (hi : (request s.cpu).active i) :
    Scanned base (request s.cpu) i t (scan t) ∧ s.path t (scanTrace t) (scan t) := by
  obtain ⟨q,run⟩ := scan_path l.ready.regs s.res.valid hi l.ready.pc l.read l.reached.live l.reached.code
    s.res.code (s.lookup hi) (s.target 480 (by decide)) (s.target 165 (by decide)) (s.target 472 (by decide))
  exact ⟨q,embed_main run⟩

theorem Loop.at_scan (l : Loop s i t) (hi : (request s.cpu).active i) : Active s (scan t) := by
  obtain ⟨q,run⟩ := l.lookup hi
  exact ⟨⟨_,l.reached.path.choose_spec.append run⟩,q.stack.trans l.reached.stack,q.live.trans l.reached.live⟩

theorem Loop.hit (l : Loop s i t) (hi : (request s.cpu).active i)
    (yes : ((request s.cpu).entryAt (byteView t.mem) i).hit ((request s.cpu).keyAt (byteView t.mem) i)) :
    s.path t (scanTrace t ++ parentTrace iterate (scan t)) (next (scan t)) ∧ Loop s (i+1) (next (scan t)) := by
  obtain ⟨q,h⟩ := l.lookup hi
  have k := l.at_scan hi
  have ret := l.ready.toCycle.hit (s.space hi) q yes
  have site := s.target 47 (by decide)
  have run := h.append (embed_main (next_path ret.pc k.code s.res.code k.live site))
  exact ⟨run,Loop.make (l.ready.hit_next (s.space hi) s.res.live site q yes)
    ⟨_,l.reached.path.choose_spec.append run⟩⟩

theorem Loop.open_call (l : Loop s i t) (hi : (request s.cpu).active i)
    (no : ¬((request s.cpu).entryAt (byteView t.mem) i).hit ((request s.cpu).keyAt (byteView t.mem) i)) :
    s.path t (scanTrace t ++ launchTrace (scan t)) (launch base (scan t)) ∧
    Validating s i (scan t) (launch base (scan t)) := by
  obtain ⟨q,h⟩ := l.lookup hi
  have k := l.at_scan hi
  have site := q.pc
  rw [if_neg no] at site
  have path := embed_main (adx := adx) (launch_path site k.live k.code s.res.code s.res.validateTarget k.push_write)
  exact ⟨h.append path,k.validate (launch_effect q.slot site k.live) hi path⟩

theorem Loop.close_call (l : Loop s i t) (hi : (request s.cpu).active i)
    (no : ¬((request s.cpu).entryAt (byteView t.mem) i).hit ((request s.cpu).keyAt (byteView t.mem) i))
    (v : Checked s i (scan t) u) {e} (pre : s.path t e u) :
    s.path u (commitTrace u ++ parentTrace iterate (commit u)) (next (commit u)) ∧
    Loop s (i+1) (next (commit u)) ∧ (commit u).rip = base+472#64 ∧ (commit u).ms = none := by
  have before := l.reached.path.choose_spec.append pre
  have q := (l.lookup hi).1
  have k := v.result
  have room := s.space hi
  have live := k.live.trans (q.live.trans l.reached.live)
  have atReturn : Active s u := ⟨⟨_,before⟩,k.stack,live⟩
  have bad := s.target 465 (by decide)
  have done := s.target 472 (by decide)
  have again := s.target 47 (by decide)
  have run := embed_main (adx := adx) (commit_path u atReturn.code s.res.code k.pc live bad done
    (s.store hi k.slot k.stack) (by rw [k.slot.entry,k.slot.key];exact room.key)
    (by rw [k.slot.entry,k.stack];exact room.point))
  have z := l.ready.toCycle.miss room q no k s.res.live bad done
  have post : Active s (commit u) := ⟨⟨_,before.append run⟩,z.stack,z.live.trans s.res.live⟩
  have path := run.append (embed_main (next_path z.pc post.code s.res.code post.live again))
  have h := l.ready.miss_next room s.res.live again bad done q no k v.saved v.outside
  exact ⟨path,Loop.make h ⟨_,before.append path⟩,z.pc,post.live⟩

end Crypto.BlsKeyCacheFill.X86_64
