import Proofs.Secp256k1Sign.X86SeedCount

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps parentTrace advance

structure SeedStart (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (tail : ByteArray) : Prop where
  active : Active fast os base a s d e
  pc : s.rip = base + BitVec.ofNat 64 (setupOffset 0)
  state : MacState (byteView s.mem) (s.regs.get .rsp) k0 v0 tail
  size : tail.size = 64
  zero : (byteView s.mem).read8 ((s.regs.get .rsp) + 120#64) = 0#8

structure SeedHeader (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (tail : ByteArray) : Prop where
  active : Active fast os base a s d e
  pc : s.rip = base + 0x399#64
  state : MacState (byteView s.mem) (s.regs.get .rsp) (advance k0 v0 tail 0).key (advance k0 v0 tail 0).value tail
  size : tail.size = 64

def headerState (s : Cpu) := runOps seedControl s
def headerTrace (s : Cpu) := parentTrace seedControl s

structure SecondSeed (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s t : Cpu) (d e : Fn) (tail : ByteArray) : Prop where
  ready : Refresh fast os base a t d e (advance k0 v0 tail 0) tail 1
  counter : t.regs.get .r13 = 17
  winner : t.regs.get .r12 = 0
  held : Held s t
  stable : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920

variable {fast os base a d e tail events} {s t u : Cpu}

theorem SeedHeader.run (h : SeedHeader fast os base a s d e tail) :
    Crypto.X86_64.Linked.LinkedReplay (family os base) a s (headerTrace s) (headerState s) :=
  seedControl_replay h.pc h.active.context.scalar.point.code h.active.live

theorem SeedHeader.pair {other d₂ e₂ tail₂} (h : SeedHeader fast os base a s d e tail)
    (g : SeedHeader fast os base other t d₂ e₂ tail₂) (_stack : s.regs.get .rsp = t.regs.get .rsp) :
    headerTrace s = headerTrace t :=
  header_public true (h.pc.trans g.pc.symm) h.active.live g.active.live

theorem SeedHeader.ready (h : SeedHeader fast os base a s d e tail) :
    let t := headerState s
    Refresh fast os base a t d e (advance k0 v0 tail 0) tail 1 ∧ t.regs.get .r13 = 17 ∧ t.regs.get .r12 = 0 ∧
      Held s t ∧ Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 := by
  have f : Header s (headerState s) true := header_effect s true h.active.live (by simp)
  refine ⟨⟨h.active.control f.frame h.run,?_,?_,?_,?_⟩,f.count,f.winner,f.frame.held,?_⟩
  · rw [f.pc,h.pc,BitVec.add_assoc]; rfl
  · rw [f.frame.held.stack,f.frame.memory]; exact h.state
  · rw [f.sep]; rfl
  · rw [f.size,h.size]; rfl
  · rw [f.frame.memory]; exact Stable.refl _ _ _

inductive FirstPath (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (tail : ByteArray) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {u t first middle last}
      (key : MacPath fast os base a 0 s (reseed k0 v0 tail 0) first u)
      (value : MacPath fast os base a 1 u ⟨(reseed k0 v0 tail 0).tag,v0⟩ middle t)
      (head : Crypto.X86_64.Linked.LinkedReplay (family os base) a t last (headerState t)) (limit : last.length ≤ 32) :
    FirstPath fast os base a s d e tail (first ++ middle ++ last) (headerState t)

theorem SeedStart.next (h : SeedStart fast os base a s d e tail)
    (p : MacPath fast os base a 0 s (reseed k0 v0 tail 0) events t) :
    MacState (byteView t.mem) (t.regs.get .rsp) (reseed k0 v0 tail 0).tag v0 tail := by
  rw [p.result.stack]
  exact MacStep.state p.result.effect (h.state.initial_ready h.zero h.size _ _)

theorem SeedStart.header {last} (h : SeedStart fast os base a s d e tail)
    (p : MacPath fast os base a 0 s (reseed k0 v0 tail 0) events u)
    (q : MacPath fast os base a 1 u ⟨(reseed k0 v0 tail 0).tag,v0⟩ last t) :
    SeedHeader fast os base a t d e tail ∧ Held s t ∧ Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 := by
  have mid := h.active.after_mac p
  have same := p.result.effect.stable h.active.context.scalar.data.shape.space (by decide)
  have rest := q.result.effect.stable mid.context.scalar.data.shape.space (by decide)
  refine ⟨⟨mid.after_mac q,q.result.pc,?_,h.size⟩,p.held.then_run q.held,control_chain same p.held rest⟩
  rw [q.result.stack]
  unfold advance
  exact mac_value q.result.effect (h.next p)

theorem SeedHeader.second (h : SeedHeader fast os base a t d e tail)
    (l : Held s t) (stable : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920) :
    SecondSeed fast os base a s (headerState t) d e tail := by
  obtain ⟨ready,count,win,held,same⟩ := h.ready
  exact ⟨ready,count,win,l.then_run held,control_chain stable l same⟩

theorem SeedStart.first_pair {other d₂ e₂ tail₂} (h : SeedStart fast os base a s d e tail)
    (g : SeedStart fast os base other t d₂ e₂ tail₂) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u w ev, FirstPath fast os base a s d e tail ev u ∧ FirstPath fast os base other t d₂ e₂ tail₂ ev w ∧
      SecondSeed fast os base a s u d e tail ∧ SecondSeed fast os base other t w d₂ e₂ tail₂ := by
  have size := h.size.trans g.size.symm
  obtain ⟨u,w,_,p,q⟩ := Active.mac_pair (j := 0) h.active g.active h.pc g.pc
    (h.state.initial_ready h.zero h.size _ _) (g.state.initial_ready g.zero g.size _ _) size stack
  have left := (h.next p).value_ready (u.regs.get .rbx) (u.regs.get .rdx)
  have right := (g.next q).value_ready (w.regs.get .rbx) (w.regs.get .rdx)
  obtain ⟨y,z,_,m,n⟩ := Active.mac_pair (j := 1) (h.active.after_mac p) (g.active.after_mac q)
    p.result.pc q.result.pc left right size (p.held.stack.trans (stack.trans q.held.stack.symm))
  obtain ⟨c,cs,ck⟩ := h.header p m
  obtain ⟨b,bs,bk⟩ := g.header q n
  have last := c.run
  rw [c.pair b (cs.stack.trans (stack.trans bs.stack.symm))] at last
  have size := show (headerTrace z).length ≤ 32 by rw [headerTrace,ECDH.X86_64.parent_trace_length]; decide +kernel
  exact ⟨_,_,_,.run p m last size,.run q n b.run size,c.second cs ck,b.second bs bk⟩

end Crypto.Secp256k1.Sign.X86_64
