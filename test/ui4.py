from playwright.sync_api import sync_playwright
with sync_playwright() as p:
    b=p.chromium.launch(executable_path='/usr/bin/google-chrome',args=['--no-sandbox']); pg=b.new_page(viewport={'width':1360,'height':900})
    errs=[]; pg.on('pageerror',lambda e:errs.append(str(e)))
    pg.goto('file:///home/claude/gc/dist/index.html'); pg.wait_for_timeout(500)
    pg.evaluate('__gc.loadExample(__gc.EXAMPLES[0])'); pg.evaluate("__gc.setMode('2d')"); pg.wait_for_timeout(200)
    pg.evaluate("__gc.state.rows[0].mf.focus()")
    T=lambda s: pg.keyboard.type(s, delay=25)
    K=pg.keyboard.press
    T('f(x)=x^2'); K('ArrowRight'); T('+3x'); K('Enter')
    T('f(a+b)'); K('Enter')
    T('sum'); T('1'); K('ArrowUp'); T('inf'); K('ArrowRight'); T('1/n^4'); K('Enter')
    T('lim'); T('_x->inf'); K('ArrowRight'); T('(1+1/x'); K('ArrowRight'); K('ArrowRight'); T('^x'); K('Enter')
    T('int'); T('0'); K('ArrowUp'); T('pi'); K('ArrowRight'); T('sin(x)^2'); K('ArrowRight'); T('dx'); K('Enter')
    T('d/dx'); K('ArrowRight'); T('(a*sin(bx))'); K('Enter')
    T('sqrt-9'); K('ArrowRight'); T('+sqrt12'); K('ArrowRight'); K('Enter'); T('int'); K('ArrowRight'); K('ArrowRight'); T('xe^x'); K('ArrowRight'); T('dx')
    K('Escape'); pg.wait_for_timeout(400)
    for r in pg.evaluate("""()=>{const R=__gc.results();return __gc.state.rows.map(x=>{const q=R.get(x.id)||{};return [x.latex,q.error||'',q.value!==undefined?__gc.E.fmt(q.value,false):'',q.sym||'',q.exact||'']})}"""): print(r)
    # switch exact forms
    for el in pg.locator('.ico.frac').all(): el.click(); pg.wait_for_timeout(80)
    pg.wait_for_timeout(300); pg.screenshot(path='test/v4.png', clip={'x':0,'y':40,'width':560,'height':860})
    print(errs or 'no errors')
    b.close()
