import sys
from playwright.sync_api import sync_playwright
URL = 'file:///home/claude/gc/dist/index.html'
with sync_playwright() as p:
    b = p.chromium.launch(executable_path='/usr/bin/google-chrome', args=['--no-sandbox'])
    pg = b.new_page(viewport={'width': 1360, 'height': 820})
    errs = []
    pg.on('pageerror', lambda e: errs.append('PAGE ' + str(e)))
    pg.on('console', lambda m: errs.append('CONSOLE ' + m.text) if m.type == 'error' else None)
    pg.goto(URL); pg.wait_for_timeout(500)
    def info():
        return pg.evaluate("""()=>{const r=__gc.results();return __gc.state.rows.map(x=>{const q=r.get(x.id)||{};return [x.type,x.latex||'',q.error||'',q.value!==undefined?__gc.E.fmt(q.value,false):'',q.graph?'G':'']})}""")
    # type into first row
    pg.keyboard.type('y=x^2')
    pg.keyboard.press('Enter')
    pg.keyboard.type('sin(x)')
    pg.keyboard.press('Enter')
    pg.keyboard.type('x+1')
    pg.keyboard.press('Control+a')
    pg.keyboard.type(')')
    pg.keyboard.type('^2')
    pg.keyboard.press('Enter')
    pg.keyboard.type('a/b')
    pg.wait_for_timeout(200)
    for r in info(): print(r)
    pg.screenshot(path='/home/claude/gc/test/s1.png')
    # add slider button
    btn = pg.locator('.sugg button').first
    btn.click(); pg.wait_for_timeout(150)
    for r in info(): print(r)
    # examples
    n = pg.evaluate('__gc.EXAMPLES.length')
    for i in range(1, n):
        pg.evaluate(f'__gc.loadExample(__gc.EXAMPLES[{i}])'); pg.wait_for_timeout(250)
        bad = [r for r in info() if r[2]]
        print(i, pg.evaluate(f'__gc.EXAMPLES[{i}].name'), 'errors:', bad)
        pg.screenshot(path=f'/home/claude/gc/test/ex{i}.png')
    # keypad
    pg.click('#kbtn'); pg.wait_for_timeout(100)
    pg.screenshot(path='/home/claude/gc/test/keypad.png')
    pg.click('#keypad [data-a="tab:fn"]'); pg.wait_for_timeout(100)
    pg.screenshot(path='/home/claude/gc/test/keypad2.png')
    print('\n'.join(errs) or 'no errors')
    b.close()
