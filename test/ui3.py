import sys
from playwright.sync_api import sync_playwright
with sync_playwright() as p:
    b=p.chromium.launch(executable_path='/usr/bin/google-chrome',args=['--no-sandbox','--use-angle=swiftshader','--enable-unsafe-swiftshader','--ignore-gpu-blocklist'])
    pg=b.new_page(viewport={'width':1440,'height':860})
    errs=[]; pg.on('pageerror',lambda e:errs.append(str(e))); pg.on('console',lambda m: errs.append('C '+m.text) if m.type=='error' else None)
    pg.goto('file:///home/claude/gc/dist/index.html'); pg.wait_for_timeout(600)
    info=lambda: pg.evaluate("""()=>{const r=__gc.results();return __gc.state.rows.map(x=>{const q=r.get(x.id)||{};return [x.latex||'',q.error||'',q.value!==undefined?__gc.E.fmt(q.value,false):'',q.sym||'',q.exact||'',q.graph?'G':'']})}""")
    n=pg.evaluate('__gc.EXAMPLES.length')
    for i in range(1,n):
        pg.evaluate(f'__gc.loadExample(__gc.EXAMPLES[{i}])'); pg.wait_for_timeout(900)
        name=pg.evaluate(f'__gc.EXAMPLES[{i}].name')
        print('##',i,name)
        for r in info():
            if r[0] or r[1]: print('   ',r)
        pg.screenshot(path=f'test/v3_{i}.png')
    # typing test
    pg.evaluate('__gc.loadExample(__gc.EXAMPLES[0])'); pg.evaluate("__gc.setMode('2d')"); pg.wait_for_timeout(300)
    pg.locator('.mq').first.click()
    pg.keyboard.type('1/3'); pg.keyboard.press('ArrowRight'); pg.keyboard.type('+1/6'); pg.keyboard.press('Enter')
    pg.keyboard.type('sum'); pg.keyboard.type('1'); pg.keyboard.press('ArrowUp'); pg.keyboard.type('infty'); pg.keyboard.press('ArrowRight'); pg.keyboard.type('1/n^2')
    pg.keyboard.press('Enter'); pg.keyboard.type('lim'); pg.keyboard.type('_x->0'); pg.keyboard.press('ArrowRight'); pg.keyboard.type('sin(x)/x')
    pg.wait_for_timeout(300)
    for r in info(): print('  typed',r)
    pg.locator('.ico.frac').first.click(); pg.wait_for_timeout(200)
    pg.screenshot(path='test/v3_typed.png')
    pg.click('#wrench'); pg.wait_for_timeout(200); pg.screenshot(path='test/v3_settings.png')
    pg.keyboard.press('Escape'); pg.click('#kbtn'); pg.wait_for_timeout(200); pg.screenshot(path='test/v3_keypad.png')
    print('\n'.join(errs) or 'no errors')
    b.close()
