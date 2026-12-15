import Proofs.BlsKeyCacheFill.RISCVWindows
import Proofs.BlsKeyCacheFill.RISCVTrace

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {s b : Session} {i : Nat} {t x u y : Position}

structure Loop (s : Session) (i : Nat) (t : Position) : Prop where
  reached : Running s t
  ready : Ready s.cpu.pc s.origin i (localCPU s t)

theorem Loop.begin (s : Session) :
    ∃ t, Route s s.first (beginTrace s.origin) t ∧ Loop s (request s.origin).first t := by
  have run := start_path s.cpu s.origin rfl s.begin.loaded s.begin.exec s.capture
  obtain ⟨t,path,z⟩ := s.begin.retire run
  have h := start_effect s.origin s.good s.valid s.apart
  exact ⟨t,path,s.begin.next path,z.transfer (h.ready s.good s.valid s.apart)⟩

theorem Loop.read (l : Loop s i t) :
    Request.read (localCPU s t).mem (request s.origin).args = request s.origin := l.ready.cursor.read_eq s.valid

theorem Loop.lookup (l : Loop s i t) (hi : (request s.origin).active i) :
    Scanned s.cpu.pc (request s.origin) i (localCPU s t) (scan (localCPU s t)) ∧
    Replay (imagesAt s.cpu) (localCPU s t) (scanTrace (localCPU s t)) (scan (localCPU s t)) :=
  scan_path s.cpu _ l.ready.regs s.valid hi l.ready.pc l.read l.reached.loaded l.reached.exec (l.reached.lookup hi)

def hitTrace (v : CPU) := scanTrace v ++ observations iterate (scan v)

theorem Loop.hit (l : Loop s i t) (hi : (request s.origin).active i)
    (yes : ((request s.origin).entryAt (localCPU s t).mem i).hit ((request s.origin).keyAt (localCPU s t).mem i)) :
    ∃ u, Route s t (hitTrace (localCPU s t)) u ∧ Loop s (i+1) u := by
  obtain ⟨q,h⟩ := l.lookup hi
  have ret := l.ready.toCycle.hit (s.space hi) q yes
  have run := h.append (next_path s.cpu _ ret.pc (h.keeps_code l.reached.loaded) (h.keeps_exec l.reached.exec))
  obtain ⟨u,path,z⟩ := l.reached.retire run
  exact ⟨u,path,l.reached.next path,z.transfer (l.ready.hit_next (s.space hi) q yes)⟩

def callTrace (v : CPU) := scanTrace v ++ launchTrace (scan v)

theorem Loop.open_call (l : Loop s i t) (hi : (request s.origin).active i)
    (no : ¬((request s.origin).entryAt (localCPU s t).mem i).hit ((request s.origin).keyAt (localCPU s t).mem i)) :
    ∃ u, Route s t (callTrace (localCPU s t)) u ∧ Validating s i (scan (localCPU s t)) u := by
  obtain ⟨q,h⟩ := l.lookup hi
  have site := q.pc
  rw [if_neg no] at site
  have run := h.append (launch_path s.cpu _ site (h.keeps_code l.reached.loaded) (h.keeps_exec l.reached.exec))
  obtain ⟨u,path,z⟩ := l.reached.retire run
  have k := launch_effect q.slot site
  exact ⟨u,path,(l.reached.next path).validate z k (q.stack.trans l.ready.stack) hi⟩

def writeTrace (v : CPU) := commitTrace v ++ observations iterate (commit v)

theorem Loop.close_call (l : Loop s i t) (hi : (request s.origin).active i)
    (no : ¬((request s.origin).entryAt (localCPU s t).mem i).hit ((request s.origin).keyAt (localCPU s t).mem i))
    (v : Checked s i (scan (localCPU s t)) u) {e} (pre : Route s t e u) :
    ∃ y, Route s u (writeTrace (localCPU s u)) y ∧ Loop s (i+1) y ∧
      (commit (localCPU s u)).pc = s.cpu.pc+214#64 := by
  have a := l.reached.next pre
  have q := (l.lookup hi).1
  have k := v.result
  have room := s.space hi
  have run := commit_path s.cpu _ a.loaded a.exec k.pc (a.store hi k.slot k.stack)
    (by rw [k.slot.entry,k.slot.key];exact room.key) (by rw [k.slot.entry,k.stack];exact room.point)
  have z := l.ready.toCycle.miss room q no k
  have all := run.append (next_path s.cpu _ z.pc (run.keeps_code a.loaded) (run.keeps_exec a.exec))
  obtain ⟨y,path,w⟩ := a.retire all
  have h := l.ready.miss_next room q no k v.saved
  exact ⟨y,path,⟨a.next path,w.transfer h⟩,z.pc⟩

end Crypto.BlsKeyCacheFill.RISCV64
