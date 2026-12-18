import Proofs.BlsMillerAdd.ARMMoves
import Proofs.BlsMillerAdd.ARMFillPath
import Proofs.BlsMillerAdd.ARMGrants

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.ARM64 (Path Trace)
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

variable {base : Word} {l : Layout} {own : Nat} {s t : State}

def stageEvents (s : State) :=
  qEvents s ++ fillEvents (afterQ s) ++ tEvents (afterOne (afterQ s))

structure Moves (base : Word) (l : Layout) (s : State) : Prop where
  rights : StageRights l s base
  q : Loop (runDecoded copyQ s) 12
  x : Pointers l (afterQ s)
  a : (afterQ s).pc = base + 280#64
  b : (afterQ s).status = .Running
  y : Pointers l (afterOne (afterQ s))
  c : (afterOne (afterQ s)).pc = base + 332#64
  d : (afterOne (afterQ s)).status = .Running
  t : Loop (runDecoded copyT (afterOne (afterQ s))) 18

theorem Ready.moves (a : Ready base l own s 252) : Moves base l s := by
  have v := a.ctx.bounds.space.valid
  have add := a.ctx.bounds.kind
  have rights := stage_rights a.ctx.memory add a.pointers a.pc (a.ctx.one rfl) (a.ctx.readOne rfl)
  obtain ⟨_,p1,k1,r1⟩ := q_effect v add a.pointers rights.readQ rights.writeQ
  have first : (afterQ s).pc = base + 280#64 := by rw [k1,a.pc,BitVec.add_assoc]; rfl
  obtain ⟨_,p2,k2,r2⟩ := one_effect p1 first rights.fill
  refine ⟨rights,?_,p1,first,r1.trans a.live,p2,k2,r2.trans (r1.trans a.live),?_⟩
  · obtain ⟨src,dst,sep⟩ := q_regions v add
    exact (q_setup a.pointers).loop (by decide) (by decide) ⟨src,dst,sep,rights.readQ,rights.writeQ⟩
  · obtain ⟨src,dst,sep⟩ := t_regions v
    exact (t_setup p2).loop (by decide) (by decide) ⟨src,dst,sep,rights.readT,rights.writeT⟩

theorem stage_path (a : Ready base l own s 252) :
    Path true base s (stageEvents s) (stagedState s) ∧ RegisterFrame platform s (stagedState s) := by
  have h := a.moves
  have loaded : (program base).CodeLoaded s.mem := a.ctx.code .main
  obtain ⟨q,f⟩ := q_path a.pointers a.pc a.live loaded h.q
  obtain ⟨r,g⟩ := fill_path h.x h.a h.b (q.keeps_code loaded) h.rights.fill
  obtain ⟨u,i⟩ := t_path h.y h.c h.d (r.keeps_code (q.keeps_code loaded)) h.t
  exact ⟨(q.append r).append u,(f.trans g).trans i⟩

theorem stage_public (a : Ready base l own s 252) (b : Ready base l own t 252) :
    stageEvents s = stageEvents t := by
  have x := a.moves
  have y := b.moves
  exact congrArg₂ List.append
    (congrArg₂ List.append (q_public a.pointers b.pointers (a.pc.trans b.pc.symm) x.q y.q)
      (fill_public x.x y.x x.a y.a x.rights.fill y.rights.fill))
    (t_public x.y y.y (x.c.trans y.c.symm) x.t y.t)

def stageCount := copyQ.length + 12 * copyCycle.length + fillZ.length +
  (copyT.length + 18 * copyCycle.length)

theorem stage_length (s : State) : (stageEvents s).length = stageCount := by
  rw [stageEvents,List.length_append,List.length_append,q_length,t_length,
    fillEvents,decodedEvents_length,stageCount]

#print axioms Ready.moves
#print axioms stage_path
#print axioms stage_public
#print axioms stage_length

end Crypto.BlsMillerAdd.ARM64
